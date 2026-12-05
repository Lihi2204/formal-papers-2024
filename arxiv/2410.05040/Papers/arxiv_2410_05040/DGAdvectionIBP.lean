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

public import Papers.arxiv_2410_05040.DGBrokenIBP

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Broken-Sobolev Advection Integration by Parts and Consistency

Develops the broken advection integration-by-parts identities for Section 4 (`sec:dg-disc`) of
Barrenechea, Pryer, and Trenam (`arXiv:2410.05040`):

* `setIntegral_cell_advection_ibp`: cellwise bilinear advection IBP on
  `W^{1,2}(K) × W^{1,2}(K)` for `ψ ∈ W^{2,∞}(Ω)`.
* `setIntegral_broken_advection_ibp`: broken advection bilinear-sum IBP on
  `BrokenH1 T × BrokenH10 T`.
* `setIntegral_broken_advection_self_eq`: broken advection self-IBP identity underlying
  `\eqref{eq:upwind-coerc}`.
* `setIntegral_broken_advection_ofW1p_eq`: broken advection consistency for `u ∈ H¹(Ω)` and
  `v ∈ BrokenH10 T`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_05040

section BrokenAdvectionIBP

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}

private lemma ae_norm_gradWkp_le (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖gradWkp ψ x‖ ≤ ‖gradWkp ψ‖ := by
  have htop : eLpNorm (gradWkp ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      eLpNormEssSup (gradWkp ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    eLpNorm_exponent_top (Lp.aestronglyMeasurable (gradWkp ψ))
  filter_upwards [eNorm_ae_le_eLpNormEssSup
    (gradWkp ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
  rw [← htop] at hx
  have hfin : eLpNorm (gradWkp ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤ := (Lp.eLpNorm_lt_top _).ne
  have hto := ENNReal.toReal_mono hfin hx
  rwa [toReal_eNorm, ← Lp.norm_def] at hto

private lemma gradWkp_ae_le_on_cell (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (K : Cell) :
    ∀ᵐ x ∂volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
      ‖gradWkp ψ x‖ ≤ ‖gradWkp ψ‖ :=
  ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (T.cellDomain_subset K))
    (ae_norm_gradWkp_le ψ)

private lemma laplacianWkp_ae_le_on_dom (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |laplacianWkp ψ x| ≤ ‖(memLp_laplacianWkp ψ).toLp (laplacianWkp ψ)‖ := by
  filter_upwards [clampedNegLaplacianWkp_ae_eq ψ] with x hx
  have h1 := norm_clampedNegLaplacianWkp_le ψ x
  rwa [hx, Real.norm_eq_abs, abs_neg] at h1

private lemma laplacianWkp_ae_le_on_cell (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (K : Cell) :
    ∀ᵐ x ∂volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
      |laplacianWkp ψ x| ≤ ‖(memLp_laplacianWkp ψ).toLp (laplacianWkp ψ)‖ :=
  ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (T.cellDomain_subset K))
    (laplacianWkp_ae_le_on_dom ψ)

private lemma ae_norm_cellGradPsiTrace_le (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (K : Cell) (i : ↥(T.mesh.cellFaces K)) :
    ∀ᵐ x ∂(μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
        Measure (EuclideanSpace ℝ (Fin d))).restrict (T.cellFacetSet K i),
      ‖cellGradPsiTrace T ψ K i x‖ ≤ ‖gradWkp ψ‖ := by
  obtain ⟨F, -, hF_bd, -, htr⟩ := exists_cellGradPsiCont T ψ K
  filter_upwards [ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet _ _ _),
    htr i] with x hx hfx
  rw [hfx]
  exact hF_bd x (frontier_subset_closure hx.1)

private lemma cellGradPsiTrace_coord_ae (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (K : Cell) (i : ↥(T.mesh.cellFaces K)) (j : Fin d) :
    ∀ᵐ x ∂(μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
        Measure (EuclideanSpace ℝ (Fin d))).restrict (T.cellFacetSet K i),
      (cellGradPsiTrace T ψ K i x) j =
        T.cellFacetTraceL K i
          (TauCeti.W1p.restrictL (T.cellDomain_subset K) (gradWkpCompW1p2 T ψ j)) x := by
  obtain ⟨F, hF_cont, -, hF_ae, htr⟩ := exists_cellGradPsiCont T ψ K
  have hFj_cont : ContinuousOn (fun x ↦ F x j)
      (closure (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_continuousOn hF_cont
  have hsub := SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)
  have hFj_val : TauCeti.W1p.value (TauCeti.W1p.restrictL (T.cellDomain_subset K)
      (gradWkpCompW1p2 T ψ j)) =ᵐ[
      volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ F x j := by
    have hv1 := TauCeti.W1p.value_restrictL_ae (T.cellDomain_subset K) (gradWkpCompW1p2 T ψ j)
    have hv2 := ae_restrict_of_ae_restrict_of_subset hsub (value_gradWkpCompW1p2_ae T ψ j)
    filter_upwards [hv1, hv2, hF_ae] with x hx1 hx2 hFx
    rw [hx1, hx2, hFx]
  have htr_j := T.cellFacetTraceL_ae_eq_of_continuousOn K i hFj_cont hFj_val
  filter_upwards [htr i, htr_j] with x hx1 hx2
  rw [hx1, hx2]

private lemma cell_advection_bulk_continuous (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (K : Cell) (z₀ : TauCeti.W1p volume (T.cellDomain K) 2) :
    Continuous fun z : TauCeti.W1p volume (T.cellDomain K) 2 ↦
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        (TauCeti.W1p.value z x * ⟪gradWkp ψ x, TauCeti.W1p.gradient z₀ x⟫_ℝ +
          TauCeti.W1p.value z₀ x * ⟪gradWkp ψ x, TauCeti.W1p.gradient z x⟫_ℝ +
          laplacianWkp ψ x * TauCeti.W1p.value z x * TauCeti.W1p.value z₀ x) := by
  let μK := volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))
  have hsub := SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)
  have hgrad_aes : AEStronglyMeasurable
      (gradWkp ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μK :=
    (Lp.aestronglyMeasurable (gradWkp ψ)).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hlap_aes : AEStronglyMeasurable (laplacianWkp ψ) μK :=
    (memLp_laplacianWkp ψ).aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hg1_mem : MemLp (fun x ↦ ⟪gradWkp ψ x, TauCeti.W1p.gradient z₀ x⟫_ℝ +
      laplacianWkp ψ x * TauCeti.W1p.value z₀ x) 2 μK := by
    have ha1 : MemLp (fun x ↦ ⟪gradWkp ψ x, TauCeti.W1p.gradient z₀ x⟫_ℝ) 2 μK := by
      refine (Lp.memLp (TauCeti.W1p.gradient z₀)).of_le_mul (c := ‖gradWkp ψ‖)
        (hgrad_aes.inner (Lp.aestronglyMeasurable (TauCeti.W1p.gradient z₀))) ?_
      filter_upwards [gradWkp_ae_le_on_cell T ψ K] with x hx
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    have ha2 : MemLp (fun x ↦ laplacianWkp ψ x * TauCeti.W1p.value z₀ x) 2 μK := by
      refine (Lp.memLp (TauCeti.W1p.value z₀)).of_le_mul
        (c := ‖(memLp_laplacianWkp ψ).toLp (laplacianWkp ψ)‖)
        (hlap_aes.mul (Lp.aestronglyMeasurable (TauCeti.W1p.value z₀))) ?_
      filter_upwards [laplacianWkp_ae_le_on_cell T ψ K] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    exact ha1.add ha2
  have hg2_mem : MemLp (fun x ↦ TauCeti.W1p.value z₀ x • gradWkp ψ x) 2 μK := by
    refine (Lp.memLp (TauCeti.W1p.value z₀)).of_le_mul (c := ‖gradWkp ψ‖)
      ((Lp.aestronglyMeasurable (TauCeti.W1p.value z₀)).smul hgrad_aes) ?_
    filter_upwards [gradWkp_ae_le_on_cell T ψ K] with x hx
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  let g1 := hg1_mem.toLp _
  let g2 := hg2_mem.toLp _
  have heq : ∀ z : TauCeti.W1p volume (T.cellDomain K) 2,
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          (TauCeti.W1p.value z x * ⟪gradWkp ψ x, TauCeti.W1p.gradient z₀ x⟫_ℝ +
            TauCeti.W1p.value z₀ x * ⟪gradWkp ψ x, TauCeti.W1p.gradient z x⟫_ℝ +
            laplacianWkp ψ x * TauCeti.W1p.value z x * TauCeti.W1p.value z₀ x) =
        ⟪TauCeti.W1p.valueL z, g1⟫_ℝ + ⟪TauCeti.W1p.gradientL z, g2⟫_ℝ := fun z ↦ by
    have hi1 : Integrable (fun x ↦ ⟪TauCeti.W1p.value z x, g1 x⟫_ℝ) μK :=
      MeasureTheory.MemLp.integrable_inner (Lp.memLp (TauCeti.W1p.value z)) (Lp.memLp g1)
    have hi2 : Integrable (fun x ↦ ⟪TauCeti.W1p.gradient z x, g2 x⟫_ℝ) μK :=
      MeasureTheory.MemLp.integrable_inner (Lp.memLp (TauCeti.W1p.gradient z)) (Lp.memLp g2)
    rw [L2.inner_def, L2.inner_def, TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply,
      ← integral_add hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [hg1_mem.coeFn_toLp, hg2_mem.coeFn_toLp] with x hx1 hx2
    rw [RCLike.inner_apply, conj_trivial, hx1, hx2, real_inner_smul_right,
      real_inner_comm (gradWkp ψ x)]
    ring
  simp_rw [heq]
  exact (TauCeti.W1p.valueL.continuous.inner continuous_const).add
    (TauCeti.W1p.gradientL.continuous.inner continuous_const)

private lemma cell_advection_facets_continuous (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (K : Cell) (z₀ : TauCeti.W1p volume (T.cellDomain K) 2) :
    Continuous fun z : TauCeti.W1p volume (T.cellDomain K) 2 ↦
      ∑ i : ↥(T.mesh.cellFaces K),
        ∫ x in T.cellFacetSet K i,
          ⟪cellGradPsiTrace T ψ K i x, T.cellNormal K i⟫_ℝ *
            (T.cellFacetTraceL K i z x * T.cellFacetTraceL K i z₀ x)
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
  refine continuous_finsetSum _ fun i _ ↦ ?_
  let μi := (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
    Measure (EuclideanSpace ℝ (Fin d))).restrict (T.cellFacetSet K i)
  have hi_mem : MemLp (fun x ↦ ⟪cellGradPsiTrace T ψ K i x, T.cellNormal K i⟫_ℝ *
      T.cellFacetTraceL K i z₀ x) 2 μi := by
    refine (Lp.memLp (T.cellFacetTraceL K i z₀)).of_le_mul (c := ‖gradWkp ψ‖)
      (((Lp.aestronglyMeasurable (cellGradPsiTrace T ψ K i)).inner
        aestronglyMeasurable_const).mul
        (Lp.aestronglyMeasurable (T.cellFacetTraceL K i z₀))) ?_
    filter_upwards [ae_norm_cellGradPsiTrace_le T ψ K i] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |⟪cellGradPsiTrace T ψ K i x, T.cellNormal K i⟫_ℝ|
        ≤ ‖cellGradPsiTrace T ψ K i x‖ * ‖T.cellNormal K i‖ := abs_real_inner_le_norm _ _
      _ = ‖cellGradPsiTrace T ψ K i x‖ := by rw [T.cellNormal_norm K i, mul_one]
      _ ≤ ‖gradWkp ψ‖ := hx
  let gi := hi_mem.toLp _
  have heqi : ∀ z : TauCeti.W1p volume (T.cellDomain K) 2,
      ∫ x in T.cellFacetSet K i,
          ⟪cellGradPsiTrace T ψ K i x, T.cellNormal K i⟫_ℝ *
            (T.cellFacetTraceL K i z x * T.cellFacetTraceL K i z₀ x)
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
        ⟪T.cellFacetTraceL K i z, gi⟫_ℝ := fun z ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hi_mem.coeFn_toLp] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx]
    ring
  simp_rw [heqi]
  exact (T.cellFacetTraceL K i).continuous.inner continuous_const

private lemma cell_advection_lhs_pointwise (gψ : EuclideanSpace ℝ (Fin d)) (lap : ℝ)
    (w_v v_v : ℝ) (g_w g_v : EuclideanSpace ℝ (Fin d)) (d_w : Fin d → ℝ)
    (u_v : Fin d → ℝ) (u_g : Fin d → ℝ)
    (hdw : ∀ j : Fin d, d_w j = g_w j * v_v + w_v * g_v j)
    (hu : ∀ j : Fin d, u_v j = gψ j)
    (hlap : (∑ j : Fin d, u_g j) = lap) :
    w_v * ⟪gψ, g_v⟫_ℝ + v_v * ⟪gψ, g_w⟫_ℝ + lap * w_v * v_v =
      ∑ j : Fin d, (d_w j * u_v j + (w_v * v_v) * u_g j) := by
  have hsum1 : (∑ j : Fin d, d_w j * u_v j) = w_v * ⟪gψ, g_v⟫_ℝ + v_v * ⟪gψ, g_w⟫_ℝ := by
    simp_rw [hdw, hu]
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum2 : (∑ j : Fin d, (w_v * v_v) * u_g j) = lap * w_v * v_v := by
    rw [← Finset.mul_sum, hlap]
    ring
  rw [Finset.sum_add_distrib, hsum1, hsum2]

private lemma cell_advection_lhs_testFunction (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (K : Cell) (φ η : 𝓓(⊤, ℝ)) :
    ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        (TauCeti.W1p.value (TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
              (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) x *
            ⟪gradWkp ψ x, TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
              (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 η)) x⟫_ℝ +
          TauCeti.W1p.value (TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
              (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 η)) x *
            ⟪gradWkp ψ x, TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
              (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) x⟫_ℝ +
          laplacianWkp ψ x *
            TauCeti.W1p.value (TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
              (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) x *
            TauCeti.W1p.value (TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
              (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 η)) x) =
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        ∑ j : Fin d, (fderiv ℝ (fun y ↦ φ y * η y) x (EuclideanSpace.single j (1 : ℝ)) *
            TauCeti.W1p.value (TauCeti.W1p.restrictL (T.cellDomain_subset K)
              (gradWkpCompW1p2 T ψ j)) x +
          (φ x * η x) * ⟪EuclideanSpace.single j (1 : ℝ),
            TauCeti.W1p.gradient (TauCeti.W1p.restrictL (T.cellDomain_subset K)
              (gradWkpCompW1p2 T ψ j)) x⟫_ℝ) := by
  let μK := volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))
  have hsub := SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)
  let wφ := TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
    (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  let vη := TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
    (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 η)
  let uK : Fin d → TauCeti.W1p volume (T.cellDomain K) 2 := fun j ↦
    TauCeti.W1p.restrictL (T.cellDomain_subset K) (gradWkpCompW1p2 T ψ j)
  have hw_val := TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
    (le_top : T.cellDomain K ≤ ⊤) φ
  have hv_val := TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
    (le_top : T.cellDomain K ≤ ⊤) η
  have hw_grad : TauCeti.W1p.gradient wφ =ᵐ[μK] ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    refine (TauCeti.W1p.gradient_restrictL_ae (le_top : T.cellDomain K ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)).trans ?_
    refine ae_restrict_of_ae_restrict_of_subset (subset_univ _) ?_
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
  have hv_grad : TauCeti.W1p.gradient vη =ᵐ[μK] ∇ (η : EuclideanSpace ℝ (Fin d) → ℝ) := by
    refine (TauCeti.W1p.gradient_restrictL_ae (le_top : T.cellDomain K ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 η)).trans ?_
    refine ae_restrict_of_ae_restrict_of_subset (subset_univ _) ?_
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 η
  have hu_val : ∀ j : Fin d, TauCeti.W1p.value (uK j) =ᵐ[μK] fun x ↦ (gradWkp ψ x) j := fun j ↦
    (TauCeti.W1p.value_restrictL_ae (T.cellDomain_subset K) (gradWkpCompW1p2 T ψ j)).trans
      (ae_restrict_of_ae_restrict_of_subset hsub (value_gradWkpCompW1p2_ae T ψ j))
  have hu_grad : ∀ j : Fin d, TauCeti.W1p.gradient (uK j) =ᵐ[μK] fun x ↦
      ContinuousLinearMap.adjoint (TauCeti.Wkp.iteratedGradient 1 ψ x)
        (EuclideanSpace.single j (1 : ℝ)) := fun j ↦
    (TauCeti.W1p.gradient_restrictL_ae (T.cellDomain_subset K) (gradWkpCompW1p2 T ψ j)).trans
      (ae_restrict_of_ae_restrict_of_subset hsub (gradient_gradWkpCompW1p2_ae T ψ j))
  refine integral_congr_ae ?_
  filter_upwards [hw_val, hv_val, hw_grad, hv_grad, ae_all_iff.mpr hu_val,
    ae_all_iff.mpr hu_grad] with x hwx hvx hwg hvg huv hug
  have hfd : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ φ y * η y) x (EuclideanSpace.single j (1 : ℝ)) =
        ((∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) j) * η x +
          φ x * ((∇ (η : EuclideanSpace ℝ (Fin d) → ℝ) x) j) := fun j ↦ by
    have h1 := ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero x).hasFDerivAt
    have h2 := ((η.contDiff.of_le (by simp)).differentiable one_ne_zero x).hasFDerivAt
    have hg1 := ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero x).hasGradientAt
    have hg2 := ((η.contDiff.of_le (by simp)).differentiable one_ne_zero x).hasGradientAt
    rw [show (fun y ↦ φ y * η y) = (⇑φ * ⇑η) from rfl, (h1.mul h2).fderiv]
    rw [add_apply, smul_apply, smul_apply, hg1.hasFDerivAt.fderiv, hg2.hasFDerivAt.fderiv,
      InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
    simp only [conj_trivial, smul_eq_mul]
    ring
  have hlap : (∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ),
      TauCeti.W1p.gradient (uK j) x⟫_ℝ) = laplacianWkp ψ x := by
    simp_rw [hug, sum_inner_single_adjoint_eq_trace, laplacianWkp_def]
  rw [hwx, hvx, hwg, hvg]
  exact cell_advection_lhs_pointwise (gradWkp ψ x) (laplacianWkp ψ x) (φ x) (η x)
    (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) (∇ (η : EuclideanSpace ℝ (Fin d) → ℝ) x)
    (fun j ↦ fderiv ℝ (fun y ↦ φ y * η y) x (EuclideanSpace.single j (1 : ℝ)))
    (fun j ↦ TauCeti.W1p.value (uK j) x)
    (fun j ↦ ⟪EuclideanSpace.single j (1 : ℝ), TauCeti.W1p.gradient (uK j) x⟫_ℝ)
    hfd huv hlap

private lemma cell_advection_rhs_pointwise (g n : EuclideanSpace ℝ (Fin d))
    (uφ uη : ℝ) (c_j : Fin d → ℝ) (hgc : ∀ j : Fin d, g j = c_j j) :
    ⟪g, n⟫_ℝ * (uφ * uη) =
      ∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ), n⟫_ℝ * ((uφ * uη) * c_j j) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hgc j, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  ring

private lemma cell_advection_rhs_testFunction (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (K : Cell) (φ η : 𝓓(⊤, ℝ)) :
    (∑ i : ↥(T.mesh.cellFaces K),
        ∫ x in T.cellFacetSet K i,
          ⟪cellGradPsiTrace T ψ K i x, T.cellNormal K i⟫_ℝ *
            (T.cellFacetTraceL K i (TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
                (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) x *
              T.cellFacetTraceL K i (TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
                (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 η)) x)
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) =
      ∑ j : Fin d, ∑ i : ↥(T.mesh.cellFaces K),
        ⟪EuclideanSpace.single j (1 : ℝ), T.cellNormal K i⟫_ℝ *
          ∫ x in T.cellFacetSet K i,
            (φ x * η x) * T.cellFacetTraceL K i
              (TauCeti.W1p.restrictL (T.cellDomain_subset K) (gradWkpCompW1p2 T ψ j)) x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
  let uK : Fin d → TauCeti.W1p volume (T.cellDomain K) 2 := fun j ↦
    TauCeti.W1p.restrictL (T.cellDomain_subset K) (gradWkpCompW1p2 T ψ j)
  have hw_val := TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
    (le_top : T.cellDomain K ≤ ⊤) φ
  have hv_val := TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
    (le_top : T.cellDomain K ≤ ⊤) η
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let μi := (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
    Measure (EuclideanSpace ℝ (Fin d))).restrict (T.cellFacetSet K i)
  have _ : IsFiniteMeasure μi := ⟨by
    rw [Measure.restrict_apply_univ]
    exact TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top (T.cellNormal_norm K)
      (T.cellThreshold K) (T.cellDomain_bdd K) i⟩
  have htr_φ := T.cellFacetTraceL_ae_eq_of_continuousOn K i φ.continuous.continuousOn hw_val
  have htr_η := T.cellFacetTraceL_ae_eq_of_continuousOn K i η.continuous.continuousOn hv_val
  have hi_j : ∀ j : Fin d, Integrable (fun x ↦
      ⟪EuclideanSpace.single j (1 : ℝ), T.cellNormal K i⟫_ℝ *
        ((φ x * η x) * T.cellFacetTraceL K i (uK j) x)) μi := fun j ↦ by
    obtain ⟨Mφ, hMφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    obtain ⟨Mη, hMη⟩ := η.continuous.bounded_above_of_compact_support η.hasCompactSupport
    have hi_base := (Lp.memLp (T.cellFacetTraceL K i (uK j))).integrable one_le_two
    have hmul := hi_base.bdd_mul (φ.continuous.mul η.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        change ‖φ x * η x‖ ≤ Mφ * Mη
        rw [norm_mul]
        exact mul_le_mul (hMφ x) (hMη x) (norm_nonneg _) ((norm_nonneg _).trans (hMφ x)))
    exact (hmul.const_mul _).congr (Eventually.of_forall fun x ↦ by
      change _ * ((φ x * η x) * _) = _
      ring)
  have hpull : (∑ j : Fin d,
      ⟪EuclideanSpace.single j (1 : ℝ), T.cellNormal K i⟫_ℝ *
        ∫ x in T.cellFacetSet K i,
          (φ x * η x) * T.cellFacetTraceL K i (uK j) x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) =
      ∑ j : Fin d, ∫ x in T.cellFacetSet K i,
        ⟪EuclideanSpace.single j (1 : ℝ), T.cellNormal K i⟫_ℝ *
          ((φ x * η x) * T.cellFacetTraceL K i (uK j) x)
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
    Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
  rw [hpull, ← integral_finsetSum Finset.univ (fun j _ ↦ hi_j j)]
  refine integral_congr_ae ?_
  filter_upwards [htr_φ, htr_η, ae_all_iff.mpr (cellGradPsiTrace_coord_ae T ψ K i)]
    with x hxφ hxη hxc
  rw [hxφ, hxη]
  exact cell_advection_rhs_pointwise (cellGradPsiTrace T ψ K i x) (T.cellNormal K i)
    (φ x) (η x) (fun j ↦ T.cellFacetTraceL K i (uK j) x) hxc

private lemma cell_advection_ibp_testFunction (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (K : Cell) (φ η : 𝓓(⊤, ℝ)) :
    ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        (TauCeti.W1p.value (TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
              (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) x *
            ⟪gradWkp ψ x, TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
              (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 η)) x⟫_ℝ +
          TauCeti.W1p.value (TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
              (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 η)) x *
            ⟪gradWkp ψ x, TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
              (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) x⟫_ℝ +
          laplacianWkp ψ x *
            TauCeti.W1p.value (TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
              (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) x *
            TauCeti.W1p.value (TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
              (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 η)) x) =
      ∑ i : ↥(T.mesh.cellFaces K),
        ∫ x in T.cellFacetSet K i,
          ⟪cellGradPsiTrace T ψ K i x, T.cellNormal K i⟫_ℝ *
            (T.cellFacetTraceL K i (TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
                (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) x *
              T.cellFacetTraceL K i (TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
                (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 η)) x)
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, T.hd⟩ 1, fun h ↦ by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, T.hd⟩) h; simp at h0⟩⟩
  let μK := volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))
  let uK : Fin d → TauCeti.W1p volume (T.cellDomain K) 2 := fun j ↦
    TauCeti.W1p.restrictL (T.cellDomain_subset K) (gradWkpCompW1p2 T ψ j)
  have hibp_j : ∀ j : Fin d,
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          (fderiv ℝ (fun y ↦ φ y * η y) x (EuclideanSpace.single j (1 : ℝ)) *
              TauCeti.W1p.value (uK j) x +
            (φ x * η x) *
              ⟪EuclideanSpace.single j (1 : ℝ), TauCeti.W1p.gradient (uK j) x⟫_ℝ) =
        ∑ i : ↥(T.mesh.cellFaces K),
          ⟪EuclideanSpace.single j (1 : ℝ), T.cellNormal K i⟫_ℝ *
            ∫ x in T.cellFacetSet K i,
              (φ x * η x) * T.cellFacetTraceL K i (uK j) x
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun j ↦ by
    simp_rw [T.cellFacetTraceL_def K]
    exact TauCeti.W1p.setIntegral_openPolyhedron_fderiv_mul_value_add_mul_inner_gradient (p := 2)
      ENNReal.ofNat_ne_top (T.cellNormal_norm K) (T.cellNormal_pairwise K) (T.cellDomain_bdd K)
      (uK j) ((φ.contDiff.mul η.contDiff).of_le (by simp)) (EuclideanSpace.single j (1 : ℝ))
  have hint_ibp : ∀ j : Fin d, Integrable
      (fun x ↦ fderiv ℝ (fun y ↦ φ y * η y) x (EuclideanSpace.single j (1 : ℝ)) *
          TauCeti.W1p.value (uK j) x +
        (φ x * η x) * ⟪EuclideanSpace.single j (1 : ℝ), TauCeti.W1p.gradient (uK j) x⟫_ℝ) μK := by
    intro j
    obtain ⟨Mφ, hMφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    obtain ⟨Mη, hMη⟩ := η.continuous.bounded_above_of_compact_support η.hasCompactSupport
    have hfd_cont : Continuous fun x ↦
        fderiv ℝ (fun y ↦ φ y * η y) x (EuclideanSpace.single j (1 : ℝ)) :=
      ((φ.contDiff.mul η.contDiff).continuous_fderiv (by simp)).clm_apply continuous_const
    have hfd_cpt : HasCompactSupport fun x ↦
        fderiv ℝ (fun y ↦ φ y * η y) x (EuclideanSpace.single j (1 : ℝ)) :=
      (φ.hasCompactSupport.mul_right.fderiv ℝ).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j (1 : ℝ)))
        (by simp)
    obtain ⟨Md, hMd⟩ := hfd_cont.bounded_above_of_compact_support hfd_cpt
    have _ := T.isFiniteMeasure_cellDomain K
    have hi1 : Integrable (fun x ↦ fderiv ℝ (fun y ↦ φ y * η y) x
        (EuclideanSpace.single j (1 : ℝ)) * TauCeti.W1p.value (uK j) x) μK :=
      ((Lp.memLp (TauCeti.W1p.value (uK j))).integrable one_le_two).bdd_mul
        hfd_cont.aestronglyMeasurable (Eventually.of_forall hMd)
    have hi2 : Integrable (fun x ↦ (φ x * η x) *
        ⟪EuclideanSpace.single j (1 : ℝ), TauCeti.W1p.gradient (uK j) x⟫_ℝ) μK := by
      have hg : Integrable (fun x ↦ ⟪EuclideanSpace.single j (1 : ℝ),
          TauCeti.W1p.gradient (uK j) x⟫_ℝ) μK :=
        (Lp.memLp ((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).compLpL 2 μK
          (TauCeti.W1p.gradient (uK j)))).integrable one_le_two |>.congr (by
          filter_upwards [(innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).coeFn_compLpL (p := 2)
            (TauCeti.W1p.gradient (uK j))] with x hx
          rw [hx, innerSL_apply_apply])
      exact hg.bdd_mul (φ.continuous.mul η.continuous).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul]
          exact mul_le_mul (hMφ x) (hMη x) (norm_nonneg _) ((norm_nonneg _).trans (hMφ x)))
    exact hi1.add hi2
  have hsum := congrArg (Finset.sum Finset.univ) (funext hibp_j)
  rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint_ibp j)] at hsum
  rw [cell_advection_lhs_testFunction T ψ K φ η, cell_advection_rhs_testFunction T ψ K φ η]
  exact hsum

/-- Cellwise bilinear advection integration by parts on `W^{1,2}(K) × W^{1,2}(K)` for
`ψ ∈ W^{2,∞}(Ω)`:
`∫_K (w ⟪∇ψ, ∇v⟫ + v ⟪∇ψ, ∇w⟫ + (Δψ) w v) = ∑_i ∫_{Γ_{K,i}} ⟪∇ψ, n_{K,i}⟫ w v`. -/
theorem setIntegral_cell_advection_ibp (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (K : Cell)
    (w v : TauCeti.W1p volume (T.cellDomain K) 2) :
    ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        (TauCeti.W1p.value w x * ⟪gradWkp ψ x, TauCeti.W1p.gradient v x⟫_ℝ +
          TauCeti.W1p.value v x * ⟪gradWkp ψ x, TauCeti.W1p.gradient w x⟫_ℝ +
          laplacianWkp ψ x * TauCeti.W1p.value w x * TauCeti.W1p.value v x) =
      ∑ i : ↥(T.mesh.cellFaces K),
        ∫ x in T.cellFacetSet K i,
          ⟪cellGradPsiTrace T ψ K i x, T.cellNormal K i⟫_ℝ *
            (T.cellFacetTraceL K i w x * T.cellFacetTraceL K i v x)
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, T.hd⟩ 1, fun h ↦ by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, T.hd⟩) h; simp at h0⟩⟩
  have hd := TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron (p := 2)
    (ν := T.cellNormal K) (c := T.cellThreshold K) ENNReal.ofNat_ne_top (T.cellDomain_bdd K)
  refine DenseRange.induction_on hd w
    (isClosed_eq (cell_advection_bulk_continuous T ψ K v)
      (cell_advection_facets_continuous T ψ K v)) fun φ ↦ ?_
  let wφ := TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
    (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hsym_cell : ∀ z : TauCeti.W1p volume (T.cellDomain K) 2,
      (∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          (TauCeti.W1p.value wφ x * ⟪gradWkp ψ x, TauCeti.W1p.gradient z x⟫_ℝ +
            TauCeti.W1p.value z x * ⟪gradWkp ψ x, TauCeti.W1p.gradient wφ x⟫_ℝ +
            laplacianWkp ψ x * TauCeti.W1p.value wφ x * TauCeti.W1p.value z x)) =
        ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          (TauCeti.W1p.value z x * ⟪gradWkp ψ x, TauCeti.W1p.gradient wφ x⟫_ℝ +
            TauCeti.W1p.value wφ x * ⟪gradWkp ψ x, TauCeti.W1p.gradient z x⟫_ℝ +
            laplacianWkp ψ x * TauCeti.W1p.value z x * TauCeti.W1p.value wφ x) := fun z ↦
    integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hsym_fac : ∀ z : TauCeti.W1p volume (T.cellDomain K) 2,
      (∑ i : ↥(T.mesh.cellFaces K),
          ∫ x in T.cellFacetSet K i,
            ⟪cellGradPsiTrace T ψ K i x, T.cellNormal K i⟫_ℝ *
              (T.cellFacetTraceL K i wφ x * T.cellFacetTraceL K i z x)
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) =
        ∑ i : ↥(T.mesh.cellFaces K),
          ∫ x in T.cellFacetSet K i,
            ⟪cellGradPsiTrace T ψ K i x, T.cellNormal K i⟫_ℝ *
              (T.cellFacetTraceL K i z x * T.cellFacetTraceL K i wφ x)
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun z ↦
    Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hcont_cell_v : Continuous fun z : TauCeti.W1p volume (T.cellDomain K) 2 ↦
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        (TauCeti.W1p.value wφ x * ⟪gradWkp ψ x, TauCeti.W1p.gradient z x⟫_ℝ +
          TauCeti.W1p.value z x * ⟪gradWkp ψ x, TauCeti.W1p.gradient wφ x⟫_ℝ +
          laplacianWkp ψ x * TauCeti.W1p.value wφ x * TauCeti.W1p.value z x) := by
    simp_rw [hsym_cell]; exact cell_advection_bulk_continuous T ψ K wφ
  have hcont_fac_v : Continuous fun z : TauCeti.W1p volume (T.cellDomain K) 2 ↦
      ∑ i : ↥(T.mesh.cellFaces K),
        ∫ x in T.cellFacetSet K i,
          ⟪cellGradPsiTrace T ψ K i x, T.cellNormal K i⟫_ℝ *
            (T.cellFacetTraceL K i wφ x * T.cellFacetTraceL K i z x)
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
    simp_rw [hsym_fac]; exact cell_advection_facets_continuous T ψ K wφ
  exact DenseRange.induction_on hd v (isClosed_eq hcont_cell_v hcont_fac_v)
    (cell_advection_ibp_testFunction T ψ K φ)

private def advCellFlux (T : PolyhedralMesh Ω Cell Face) (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (w : BrokenH1 T) (v : BrokenH10 T) (K : Cell) (i : ↥(T.mesh.cellFaces K)) : ℝ :=
  ∫ x in T.cellFacetSet K i,
    ⟪cellGradPsiTrace T ψ K i x, T.cellNormal K i⟫_ℝ *
      (T.cellFacetTraceL K i (w K) x * T.cellFacetTraceL K i (v.1 K) x)
      ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]

private lemma advCellFlux_boundary_eq_zero (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w : BrokenH1 T) (v : BrokenH10 T) (K : Cell) (e : Face)
    (he : e ∈ T.mesh.cellFaces K) (hbd : e ∈ T.boundaryFaces) :
    advCellFlux T ψ w v K ⟨e, he⟩ = 0 := by
  have hv0 := ((hasZeroBoundaryTrace_def T v.1).mp ((mem_brokenH10Submodule_iff T).mp v.2))
    K e he hbd
  have hae0 : (fun x ↦ ⟪cellGradPsiTrace T ψ K ⟨e, he⟩ x, T.cellNormal K ⟨e, he⟩⟫_ℝ *
      (T.cellFacetTraceL K ⟨e, he⟩ (w K) x * T.cellFacetTraceL K ⟨e, he⟩ (v.1 K) x)) =ᵐ[
      (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
        Measure (EuclideanSpace ℝ (Fin d))).restrict (T.cellFacetSet K ⟨e, he⟩)]
      (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
      Measure (EuclideanSpace ℝ (Fin d))).restrict (T.cellFacetSet K ⟨e, he⟩))] with x hx
    have hvx : (T.cellFacetTraceL K ⟨e, he⟩ (v.1 K) x) =
        (0 : Lp ℝ 2 ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
          Measure (EuclideanSpace ℝ (Fin d))).restrict (T.cellFacetSet K ⟨e, he⟩))) x := by
      rw [hv0]
    rw [hvx, hx, Pi.zero_apply, mul_zero, mul_zero]
  exact (integral_congr_ae hae0).trans (integral_zero _ _)

private lemma advCellFlux_left_eq (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w : BrokenH1 T) (v : BrokenH10 T)
    (e : ↥T.mesh.interiorFaces) :
    advCellFlux T ψ w v (T.faceLeft e) (T.leftIdx e) =
      ∫ x in T.interiorFacetSet e,
        gradPsiDotNormal T ψ e x * (traceLeft T w e x * traceLeft T v.1 e x)
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
  dsimp only [advCellFlux]
  refine integral_congr_ae ?_
  filter_upwards [gradPsiDotNormal_ae_eq T ψ e] with x hdot
  rw [hdot, gradPsiTrace_def, PolyhedralMesh.faceUnitNormal_def, real_inner_comm,
    traceLeft_def, traceLeft_def]

private lemma advCellFlux_right_eq (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w : BrokenH1 T) (v : BrokenH10 T)
    (e : ↥T.mesh.interiorFaces) :
    advCellFlux T ψ w v (T.faceRight e) (T.rightIdx e) =
      - ∫ x in T.interiorFacetSet e,
          gradPsiDotNormal T ψ e x * (traceRight T w e x * traceRight T v.1 e x)
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
  have hm_eq : advCellFlux T ψ w v (T.faceRight e) (T.rightIdx e) =
      ∫ x in T.interiorFacetSet e,
        ⟪cellGradPsiTrace T ψ (T.faceRight e) (T.rightIdx e) x,
          T.cellNormal (T.faceRight e) (T.rightIdx e)⟫_ℝ *
          (T.cellFacetTraceL (T.faceRight e) (T.rightIdx e) (w (T.faceRight e)) x *
            T.cellFacetTraceL (T.faceRight e) (T.rightIdx e) (v.1 (T.faceRight e)) x)
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
    congrArg (fun μ ↦ ∫ x,
      ⟪cellGradPsiTrace T ψ (T.faceRight e) (T.rightIdx e) x,
        T.cellNormal (T.faceRight e) (T.rightIdx e)⟫_ℝ *
        (T.cellFacetTraceL (T.faceRight e) (T.rightIdx e) (w (T.faceRight e)) x *
          T.cellFacetTraceL (T.faceRight e) (T.rightIdx e) (v.1 (T.faceRight e)) x) ∂μ)
      (T.facetMeasure_right_eq e)
  rw [hm_eq, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [gradPsiDotNormal_ae_eq T ψ e, gradPsiTrace_ae_eq_right T ψ e,
    traceRight_ae_eq_polyhedronFacetTrace T w e,
    traceRight_ae_eq_polyhedronFacetTrace T v.1 e] with x hdot hgt hwt hvt
  rw [hdot, T.cellNormal_right_eq_neg_left e, ← PolyhedralMesh.faceUnitNormal_def T e,
    inner_neg_right, real_inner_comm (T.faceUnitNormal e), ← hgt, ← hwt, ← hvt]
  ring

private lemma advCellFlux_pair_eq (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w : BrokenH1 T) (v : BrokenH10 T)
    (e : ↥T.mesh.interiorFaces) :
    advCellFlux T ψ w v (T.faceLeft e) (T.leftIdx e) +
        advCellFlux T ψ w v (T.faceRight e) (T.rightIdx e) =
      ∫ x in T.interiorFacetSet e,
        gradPsiDotNormal T ψ e x *
          (traceLeft T w e x * traceLeft T v.1 e x -
            traceRight T w e x * traceRight T v.1 e x)
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
  have _ := T.isFiniteMeasure_facetMeasure e
  have hgrad_aes : AEStronglyMeasurable (gradPsiDotNormal T ψ e) (T.facetMeasure e) :=
    Lp.aestronglyMeasurable _
  have hiL : Integrable (fun x ↦ gradPsiDotNormal T ψ e x *
      (traceLeft T w e x * traceLeft T v.1 e x)) (T.facetMeasure e) := by
    have hw_mem : MemLp (fun x ↦ gradPsiDotNormal T ψ e x * traceLeft T w e x) 2
        (T.facetMeasure e) := by
      refine (Lp.memLp (traceLeft T w e)).of_le_mul (c := ‖gradWkp ψ‖)
        (hgrad_aes.mul (Lp.aestronglyMeasurable (traceLeft T w e))) ?_
      filter_upwards [abs_gradPsiDotNormal_ae_le T ψ e] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    exact (hw_mem.integrable_mul (Lp.memLp (traceLeft T v.1 e))).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  have hiR : Integrable (fun x ↦ gradPsiDotNormal T ψ e x *
      (traceRight T w e x * traceRight T v.1 e x)) (T.facetMeasure e) := by
    have hw_mem : MemLp (fun x ↦ gradPsiDotNormal T ψ e x * traceRight T w e x) 2
        (T.facetMeasure e) := by
      refine (Lp.memLp (traceRight T w e)).of_le_mul (c := ‖gradWkp ψ‖)
        (hgrad_aes.mul (Lp.aestronglyMeasurable (traceRight T w e))) ?_
      filter_upwards [abs_gradPsiDotNormal_ae_le T ψ e] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    exact (hw_mem.integrable_mul (Lp.memLp (traceRight T v.1 e))).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  rw [advCellFlux_left_eq T ψ w v e, advCellFlux_right_eq T ψ w v e, ← sub_eq_add_neg,
    ← integral_sub hiL hiR]
  refine integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- Broken advection bilinear-sum integration by parts for `w ∈ BrokenH1 T`, `v ∈ BrokenH10 T`,
and `ψ ∈ W^{2,∞}(Ω)`:
`∑_K ∫_K (w ⟪∇ψ, ∇v⟫ + v ⟪∇ψ, ∇w⟫ + (Δψ) w v) =
  ∑_e ∫_e (∇ψ · n_e) (w|_{K₁} v|_{K₁} - w|_{K₂} v|_{K₂})`. -/
theorem setIntegral_broken_advection_ibp (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w : BrokenH1 T) (v : BrokenH10 T) :
    (∑ K ∈ (@Finset.univ Cell T.fintypeCell),
        ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          (TauCeti.W1p.value (w K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v.1 K) x⟫_ℝ +
            TauCeti.W1p.value (v.1 K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (w K) x⟫_ℝ +
            laplacianWkp ψ x * TauCeti.W1p.value (w K) x * TauCeti.W1p.value (v.1 K) x)) =
      ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e,
          gradPsiDotNormal T ψ e x *
            (traceLeft T w e x * traceLeft T v.1 e x -
              traceRight T w e x * traceRight T v.1 e x)
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
  let _ := T.fintypeCell
  calc (∑ K : Cell, ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          (TauCeti.W1p.value (w K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v.1 K) x⟫_ℝ +
            TauCeti.W1p.value (v.1 K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (w K) x⟫_ℝ +
            laplacianWkp ψ x * TauCeti.W1p.value (w K) x * TauCeti.W1p.value (v.1 K) x))
      = ∑ K : Cell, ∑ i : ↥(T.mesh.cellFaces K), advCellFlux T ψ w v K i :=
          Finset.sum_congr rfl fun K _ ↦ setIntegral_cell_advection_ibp T ψ K (w K) (v.1 K)
    _ = ∑ e : ↥T.mesh.interiorFaces,
          (advCellFlux T ψ w v (T.faceLeft e) (T.leftIdx e) +
            advCellFlux T ψ w v (T.faceRight e) (T.rightIdx e)) :=
          sum_cells_facets_eq_interior T (advCellFlux T ψ w v)
            (advCellFlux_boundary_eq_zero T ψ w v)
    _ = ∑ e : ↥T.mesh.interiorFaces,
          ∫ x in T.interiorFacetSet e,
            gradPsiDotNormal T ψ e x *
              (traceLeft T w e x * traceLeft T v.1 e x -
                traceRight T w e x * traceRight T v.1 e x)
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
          Finset.sum_congr rfl fun e _ ↦ advCellFlux_pair_eq T ψ w v e

/-- Broken advection self-IBP identity underlying `\eqref{eq:upwind-coerc}`: for `w ∈ BrokenH10 T`
and `ψ ∈ W^{2,∞}(Ω)`,
`∑_K ∫_K w ⟪∇ψ, ∇w⟫ - ∑_e ∫_e (∇ψ · n_e) {{w}} ⌊w⌋ = ∑_K (- (1/2) ∫_K w² Δψ)`. -/
theorem setIntegral_broken_advection_self_eq (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w : BrokenH10 T) :
    (∑ K ∈ (@Finset.univ Cell T.fintypeCell),
        ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.W1p.value (w.1 K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (w.1 K) x⟫_ℝ) -
      ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e,
          gradPsiDotNormal T ψ e x * avg T w.1 e x * uJump T w.1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      ∑ K ∈ (@Finset.univ Cell T.fintypeCell),
        (-(1 / 2 : ℝ) * ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          (TauCeti.W1p.value (w.1 K) x) ^ 2 * laplacianWkp ψ x) := by
  let _ := T.fintypeCell
  have hibp := setIntegral_broken_advection_ibp T ψ w.1 w
  have hsub := fun K : Cell ↦ SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)
  have hcell : ∀ K : Cell,
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          (TauCeti.W1p.value (w.1 K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (w.1 K) x⟫_ℝ +
            TauCeti.W1p.value (w.1 K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (w.1 K) x⟫_ℝ +
            laplacianWkp ψ x * TauCeti.W1p.value (w.1 K) x * TauCeti.W1p.value (w.1 K) x) =
        2 * (∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            TauCeti.W1p.value (w.1 K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (w.1 K) x⟫_ℝ) +
          ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            (TauCeti.W1p.value (w.1 K) x) ^ 2 * laplacianWkp ψ x := by
    intro K
    let μK := volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))
    have hgrad_aes : AEStronglyMeasurable
        (gradWkp ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μK :=
      (Lp.aestronglyMeasurable (gradWkp ψ)).mono_measure (Measure.restrict_mono (hsub K) le_rfl)
    have hlap_aes : AEStronglyMeasurable (laplacianWkp ψ) μK :=
      (memLp_laplacianWkp ψ).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (hsub K) le_rfl)
    have hi1 : Integrable (fun x ↦ TauCeti.W1p.value (w.1 K) x *
        ⟪gradWkp ψ x, TauCeti.W1p.gradient (w.1 K) x⟫_ℝ) μK := by
      have hm : MemLp (fun x ↦ ⟪gradWkp ψ x, TauCeti.W1p.gradient (w.1 K) x⟫_ℝ) 2 μK := by
        refine (Lp.memLp (TauCeti.W1p.gradient (w.1 K))).of_le_mul (c := ‖gradWkp ψ‖)
          (hgrad_aes.inner (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (w.1 K)))) ?_
        filter_upwards [gradWkp_ae_le_on_cell T ψ K] with x hx
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      exact ((Lp.memLp (TauCeti.W1p.value (w.1 K))).integrable_mul hm).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hi2 : Integrable (fun x ↦ (TauCeti.W1p.value (w.1 K) x) ^ 2 * laplacianWkp ψ x) μK := by
      have hm : MemLp (fun x ↦ laplacianWkp ψ x * TauCeti.W1p.value (w.1 K) x) 2 μK := by
        refine (Lp.memLp (TauCeti.W1p.value (w.1 K))).of_le_mul
          (c := ‖(memLp_laplacianWkp ψ).toLp (laplacianWkp ψ)‖)
          (hlap_aes.mul (Lp.aestronglyMeasurable (TauCeti.W1p.value (w.1 K)))) ?_
        filter_upwards [laplacianWkp_ae_le_on_cell T ψ K] with x hx
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      exact (hm.integrable_mul (Lp.memLp (TauCeti.W1p.value (w.1 K)))).congr
        (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
    rw [← integral_const_mul, ← integral_add (hi1.const_mul 2) hi2]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hrhs : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
          gradPsiDotNormal T ψ e x *
            (traceLeft T w.1 e x * traceLeft T w.1 e x -
              traceRight T w.1 e x * traceRight T w.1 e x)
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
        2 * ∫ x in T.interiorFacetSet e,
          gradPsiDotNormal T ψ e x * avg T w.1 e x * uJump T w.1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [avg_ae_eq T w.1 e, uJump_ae_eq T w.1 e] with x ha hj
    rw [ha, hj]
    ring
  simp_rw [hcell, Finset.sum_add_distrib, ← Finset.mul_sum, hrhs] at hibp
  rw [← Finset.mul_sum] at hibp
  simp_rw [← Finset.mul_sum]
  linarith

/-- Broken advection consistency identity for global `u ∈ H¹(Ω)` and `v ∈ BrokenH10 T`:
`∑_K ∫_K u ⟪∇ψ, ∇v⟫ - ∑_e ∫_e (∇ψ · n_e) {{u}} ⌊v⌋ =
  - ∫_Ω (⟪∇ψ, ∇u⟫ + (Δψ) u) (globalL2 v)`. -/
theorem setIntegral_broken_advection_ofW1p_eq (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (u : TauCeti.W1p volume Ω 2) (v : BrokenH10 T) :
    (∑ K ∈ (@Finset.univ Cell T.fintypeCell),
        ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.W1p.value (BrokenH1.ofW1p T u K) x *
            ⟪gradWkp ψ x, TauCeti.W1p.gradient (v.1 K) x⟫_ℝ) -
      ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e,
          gradPsiDotNormal T ψ e x *
            avg T (BrokenH1.ofW1p T u) e x * uJump T v.1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      - ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (⟪gradWkp ψ x, TauCeti.W1p.gradient u x⟫_ℝ +
          laplacianWkp ψ x * TauCeti.W1p.value u x) *
          BrokenH1.globalL2 T v.1 x := by
  let _ := T.fintypeCell
  have hibp := setIntegral_broken_advection_ibp T ψ (BrokenH1.ofW1p T u) v
  have hcell_split : ∀ K : Cell,
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          (TauCeti.W1p.value (BrokenH1.ofW1p T u K) x *
              ⟪gradWkp ψ x, TauCeti.W1p.gradient (v.1 K) x⟫_ℝ +
            TauCeti.W1p.value (v.1 K) x *
              ⟪gradWkp ψ x, TauCeti.W1p.gradient (BrokenH1.ofW1p T u K) x⟫_ℝ +
            laplacianWkp ψ x * TauCeti.W1p.value (BrokenH1.ofW1p T u K) x *
              TauCeti.W1p.value (v.1 K) x) =
        (∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            TauCeti.W1p.value (BrokenH1.ofW1p T u K) x *
              ⟪gradWkp ψ x, TauCeti.W1p.gradient (v.1 K) x⟫_ℝ) +
          ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            (⟪gradWkp ψ x, TauCeti.W1p.gradient u x⟫_ℝ +
              laplacianWkp ψ x * TauCeti.W1p.value u x) *
              BrokenH1.globalL2 T v.1 x := by
    intro K
    let μK := volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))
    have hsub := SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)
    have hgrad_aes : AEStronglyMeasurable
        (gradWkp ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μK :=
      (Lp.aestronglyMeasurable (gradWkp ψ)).mono_measure (Measure.restrict_mono hsub le_rfl)
    have hlap_aes : AEStronglyMeasurable (laplacianWkp ψ) μK :=
      (memLp_laplacianWkp ψ).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hsub le_rfl)
    have hi1 : Integrable (fun x ↦ TauCeti.W1p.value (BrokenH1.ofW1p T u K) x *
        ⟪gradWkp ψ x, TauCeti.W1p.gradient (v.1 K) x⟫_ℝ) μK := by
      have hm : MemLp (fun x ↦ ⟪gradWkp ψ x, TauCeti.W1p.gradient (v.1 K) x⟫_ℝ) 2 μK := by
        refine (Lp.memLp (TauCeti.W1p.gradient (v.1 K))).of_le_mul (c := ‖gradWkp ψ‖)
          (hgrad_aes.inner (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (v.1 K)))) ?_
        filter_upwards [gradWkp_ae_le_on_cell T ψ K] with x hx
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      exact ((Lp.memLp (TauCeti.W1p.value (BrokenH1.ofW1p T u K))).integrable_mul hm).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hi2 : Integrable (fun x ↦ TauCeti.W1p.value (v.1 K) x *
        ⟪gradWkp ψ x, TauCeti.W1p.gradient (BrokenH1.ofW1p T u K) x⟫_ℝ +
        laplacianWkp ψ x * TauCeti.W1p.value (BrokenH1.ofW1p T u K) x *
          TauCeti.W1p.value (v.1 K) x) μK := by
      have hm1 : MemLp (fun x ↦ ⟪gradWkp ψ x,
          TauCeti.W1p.gradient (BrokenH1.ofW1p T u K) x⟫_ℝ) 2 μK := by
        refine (Lp.memLp (TauCeti.W1p.gradient (BrokenH1.ofW1p T u K))).of_le_mul
          (c := ‖gradWkp ψ‖) (hgrad_aes.inner (Lp.aestronglyMeasurable
            (TauCeti.W1p.gradient (BrokenH1.ofW1p T u K)))) ?_
        filter_upwards [gradWkp_ae_le_on_cell T ψ K] with x hx
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      have hm2 : MemLp (fun x ↦ laplacianWkp ψ x *
          TauCeti.W1p.value (BrokenH1.ofW1p T u K) x) 2 μK := by
        refine (Lp.memLp (TauCeti.W1p.value (BrokenH1.ofW1p T u K))).of_le_mul
          (c := ‖(memLp_laplacianWkp ψ).toLp (laplacianWkp ψ)‖)
          (hlap_aes.mul (Lp.aestronglyMeasurable (TauCeti.W1p.value (BrokenH1.ofW1p T u K)))) ?_
        filter_upwards [laplacianWkp_ae_le_on_cell T ψ K] with x hx
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      exact (((Lp.memLp (TauCeti.W1p.value (v.1 K))).integrable_mul hm1).congr
        (Eventually.of_forall fun _ ↦ rfl)).add
        ((hm2.integrable_mul (Lp.memLp (TauCeti.W1p.value (v.1 K)))).congr
          (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]))
    have hsplit_add := integral_add hi1 hi2
    have h2_eq :
        ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            (TauCeti.W1p.value (v.1 K) x *
                ⟪gradWkp ψ x, TauCeti.W1p.gradient (BrokenH1.ofW1p T u K) x⟫_ℝ +
              laplacianWkp ψ x * TauCeti.W1p.value (BrokenH1.ofW1p T u K) x *
                TauCeti.W1p.value (v.1 K) x) =
          ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            (⟪gradWkp ψ x, TauCeti.W1p.gradient u x⟫_ℝ +
              laplacianWkp ψ x * TauCeti.W1p.value u x) *
              BrokenH1.globalL2 T v.1 x := by
      refine integral_congr_ae ?_
      filter_upwards [BrokenH1.value_ofW1p_ae T u K, BrokenH1.grad_ofW1p_ae T u K,
        BrokenH1.globalL2_ae_eq_cell T v.1 K] with x hxu hxg hxv
      rw [← BrokenH1.grad_def T (BrokenH1.ofW1p T u) K, hxg, hxu, hxv]
      ring
    rw [← h2_eq, ← hsplit_add]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hrhs_eq : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
          gradPsiDotNormal T ψ e x *
            (traceLeft T (BrokenH1.ofW1p T u) e x * traceLeft T v.1 e x -
              traceRight T (BrokenH1.ofW1p T u) e x * traceRight T v.1 e x)
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
        ∫ x in T.interiorFacetSet e,
          gradPsiDotNormal T ψ e x * avg T (BrokenH1.ofW1p T u) e x * uJump T v.1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    have havg := avg_ofW1p_eq_traceLeft T u e
    have htr := traceLeft_ofW1p_eq_traceRight T u e
    refine integral_congr_ae ?_
    filter_upwards [uJump_ae_eq T v.1 e] with x hj
    rw [havg, ← htr, hj]
    ring
  have hint_dom : IntegrableOn (fun x ↦ (⟪gradWkp ψ x, TauCeti.W1p.gradient u x⟫_ℝ +
      laplacianWkp ψ x * TauCeti.W1p.value u x) * BrokenH1.globalL2 T v.1 x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
    have hm1 : MemLp (fun x ↦ ⟪gradWkp ψ x, TauCeti.W1p.gradient u x⟫_ℝ) 2 μΩ := by
      refine (Lp.memLp (TauCeti.W1p.gradient u)).of_le_mul (c := ‖gradWkp ψ‖)
        ((Lp.aestronglyMeasurable (gradWkp ψ)).inner
          (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u))) ?_
      filter_upwards [ae_norm_gradWkp_le ψ] with x hx
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    have hm2 : MemLp (fun x ↦ laplacianWkp ψ x * TauCeti.W1p.value u x) 2 μΩ := by
      refine (Lp.memLp (TauCeti.W1p.value u)).of_le_mul
        (c := ‖(memLp_laplacianWkp ψ).toLp (laplacianWkp ψ)‖)
        ((memLp_laplacianWkp ψ).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable (TauCeti.W1p.value u))) ?_
      filter_upwards [laplacianWkp_ae_le_on_dom ψ] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    exact ((hm1.add hm2).integrable_mul (Lp.memLp (BrokenH1.globalL2 T v.1))).congr
      (Eventually.of_forall fun _ ↦ rfl)
  simp_rw [hcell_split, Finset.sum_add_distrib, hrhs_eq] at hibp
  rw [← T.setIntegral_domain_eq_sum_cells hint_dom] at hibp
  linarith

end BrokenAdvectionIBP

end Papers.arxiv_2410_05040

end
