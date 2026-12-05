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

public import Papers.arxiv_2410_05040.SemiDiscrete
public import Papers.arxiv_2410_05040.DGScheme
public import Papers.arxiv_2410_05040.DGBoundedness

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Section 4.1: Consistency, Galerkin Orthogonality, and Repaired Strang Lemma

Formalizes the consistency and error-analysis results of Section 4.1 (`sec:dg-a-priori`) of
Barrenechea, Pryer, and Trenam (`arXiv:2410.05040`):

* `strong_ae_eq_of_cA_eq`: strong-form PDE identification `u - τ (Δu + ∇ψ · ∇u + (Δψ) u) = u_prev`
  a.e. on `Ω` from the weak semi-discrete equation `\eqref{eq:dd-semi}` when `u ∈ H²(Ω) ∩ H¹₀(Ω)`.
* `cAh_consistent_of_Wkp`: bilinear form consistency `\eqref{eq:bilinear-form-consistency}`.
* `dg_galerkin_orthogonality` (`lem:Galerkin-orthog`).
* `dg_strang_lemma`: repaired Strang-type a priori bound (`lem:Strang-type-lemma`) using
  `dgStarAugNorm`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_05040

section ConsistencyAndStrang

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}
variable (T : PolyhedralMesh Ω Cell Face)

/-- Vector jump `⟦v⟧` vanishes for global `W^{1,2}(Ω)` functions across interior facets. -/
theorem jumpVec_ofW1p_eq_zero (v : TauCeti.W1p volume Ω 2)
    (e : ↥T.mesh.interiorFaces) : jumpVec T (BrokenH1.ofW1p T v) e = 0 :=
  norm_eq_zero.mp ((norm_jumpVec_eq_norm_uJump T (BrokenH1.ofW1p T v) e).trans
    (by rw [uJump_ofW1p_eq_zero, norm_zero]))

private theorem formA_testFunction_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Cell Face : Type*} (T : PolyhedralMesh Ω Cell Face)
    (u : TauCeti.Wkp volume Ω 2 2) (uH10 : TauCeti.W1p0 volume Ω 2)
    (hu_eq : (uH10 : TauCeti.W1p volume Ω 2) = TauCeti.Wkp.lowerOrder 1 u)
    (φ : 𝓓(Ω, ℝ)) :
    let vφ : TauCeti.W1p0 volume Ω 2 :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    formA uH10 vφ = - ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      laplacianWkp2 u x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  intro vφ
  have _ := T.isFiniteMeasure_domain
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let u1 := (uH10 : TauCeti.W1p volume Ω 2)
  let vB : BrokenH10 T :=
    ⟨BrokenH1.ofW1p T (vφ : TauCeti.W1p volume Ω 2),
      (mem_brokenH10Submodule_iff T).mpr (hasZeroBoundaryTrace_ofW1p0 T vφ)⟩
  have hvB_eq : vB.1 = BrokenH1.ofW1p T (vφ : TauCeti.W1p volume Ω 2) := rfl
  have hval_φ : TauCeti.W1p.value (vφ : TauCeti.W1p volume Ω 2) =ᵐ[μΩ]
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    TauCeti.W1p.value_ofTestFunctionₗ_ae φ
  have hglob_φ : (BrokenH1.globalL2 T vB.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μΩ]
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [hvB_eq, BrokenH1.globalL2_ofW1p]; exact hval_φ
  have hintA : IntegrableOn (fun x ↦ ⟪TauCeti.W1p.gradient u1 x,
      TauCeti.W1p.gradient (vφ : TauCeti.W1p volume Ω 2) x⟫_ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    ((Lp.memLp (TauCeti.W1p.gradient u1)).norm.integrable_mul
      (Lp.memLp (TauCeti.W1p.gradient (vφ : TauCeti.W1p volume Ω 2))).norm).mono'
      ((Lp.aestronglyMeasurable _).inner (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  rw [formA_def, T.setIntegral_domain_eq_sum_cells hintA]
  have hcell : ∀ K : Cell, ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        ⟪TauCeti.W1p.gradient u1 x, TauCeti.W1p.gradient (vφ : TauCeti.W1p volume Ω 2) x⟫_ℝ =
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T (BrokenH2.ofWkp T u)) K x,
          BrokenH1.grad T vB.1 K x⟫_ℝ := fun K ↦ by
    refine integral_congr_ae ?_
    have h1 := BrokenH1.grad_ofW1p_ae T (TauCeti.Wkp.lowerOrder 1 u) K
    have h2 := BrokenH1.grad_ofW1p_ae T (vφ : TauCeti.W1p volume Ω 2) K
    rw [← BrokenH2.toBrokenH1_ofWkp T u] at h1
    rw [← hvB_eq] at h2
    filter_upwards [h1, h2] with x hx1 hx2
    dsimp only [u1]
    rw [hx1, hx2, hu_eq]
  have hfacet : ∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
        ⟪jumpVec T vB.1 e x, avgGrad T (BrokenH2.ofWkp T u) e x⟫_ℝ
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ integral_eq_zero_of_ae ?_
    have hj : jumpVec T vB.1 e = 0 := by
      rw [hvB_eq]; exact jumpVec_ofW1p_eq_zero T (vφ : TauCeti.W1p volume Ω 2) e
    filter_upwards [hj ▸ Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 (T.facetMeasure e)]
      with x hx
    simp only [hx, Pi.zero_apply, inner_zero_left]
  have hibp := setIntegral_broken_diffusion_h2_eq T u vB
  have hdom : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        laplacianWkp2 u x * BrokenH1.globalL2 T vB.1 x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        laplacianWkp2 u x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    refine integral_congr_ae (hglob_φ.mono fun x hx ↦ ?_); dsimp only; rw [hx]
  simp_rw [hcell]
  linarith

private theorem formB_testFunction_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Cell Face : Type*} (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (u : TauCeti.Wkp volume Ω 2 2) (uH10 : TauCeti.W1p0 volume Ω 2)
    (hu_eq : (uH10 : TauCeti.W1p volume Ω 2) = TauCeti.Wkp.lowerOrder 1 u)
    (φ : 𝓓(Ω, ℝ)) :
    let vφ : TauCeti.W1p0 volume Ω 2 :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    let u1 := (uH10 : TauCeti.W1p volume Ω 2)
    formB ψ uH10 vφ = - ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
        laplacianWkp ψ x * TauCeti.W1p.value u1 x) * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  intro vφ u1
  have _ := T.isFiniteMeasure_domain
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let vB : BrokenH10 T :=
    ⟨BrokenH1.ofW1p T (vφ : TauCeti.W1p volume Ω 2),
      (mem_brokenH10Submodule_iff T).mpr (hasZeroBoundaryTrace_ofW1p0 T vφ)⟩
  have hvB_eq : vB.1 = BrokenH1.ofW1p T (vφ : TauCeti.W1p volume Ω 2) := rfl
  have hval_φ : TauCeti.W1p.value (vφ : TauCeti.W1p volume Ω 2) =ᵐ[μΩ]
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    TauCeti.W1p.value_ofTestFunctionₗ_ae φ
  have hglob_φ : (BrokenH1.globalL2 T vB.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μΩ]
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [hvB_eq, BrokenH1.globalL2_ofW1p]; exact hval_φ
  have hmem_u : MemLp (TauCeti.W1p.value u1) 2 μΩ := Lp.memLp _
  have hintB : IntegrableOn (fun x ↦ TauCeti.W1p.value u1 x *
      ⟪gradWkp ψ x, TauCeti.W1p.gradient (vφ : TauCeti.W1p volume Ω 2) x⟫_ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
    have hm : MemLp (fun x ↦ ⟪gradWkp ψ x,
        TauCeti.W1p.gradient (vφ : TauCeti.W1p volume Ω 2) x⟫_ℝ) 2 μΩ := by
      refine (Lp.memLp (TauCeti.W1p.gradient (vφ : TauCeti.W1p volume Ω 2))).of_le_mul
        (c := ‖gradWkp ψ‖)
        ((Lp.aestronglyMeasurable (gradWkp ψ)).inner
          (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (vφ : TauCeti.W1p volume Ω 2)))) ?_
      filter_upwards [ae_norm_gradWkp_le ψ] with x hx
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    exact hmem_u.integrable_mul hm
  rw [formB_def, T.setIntegral_domain_eq_sum_cells hintB]
  have hcell : ∀ K : Cell, ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value u1 x *
          ⟪gradWkp ψ x, TauCeti.W1p.gradient (vφ : TauCeti.W1p volume Ω 2) x⟫_ℝ =
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (BrokenH1.ofW1p T (TauCeti.Wkp.lowerOrder 1 u) K) x *
          ⟪gradWkp ψ x, TauCeti.W1p.gradient (vB.1 K) x⟫_ℝ := fun K ↦ by
    refine integral_congr_ae ?_
    have h1 := BrokenH1.value_ofW1p_ae T (TauCeti.Wkp.lowerOrder 1 u) K
    have h2 := BrokenH1.grad_ofW1p_ae T (vφ : TauCeti.W1p volume Ω 2) K
    rw [← hvB_eq, BrokenH1.grad_def] at h2
    filter_upwards [h1, h2] with x hx1 hx2
    dsimp only [u1]
    rw [hx1, hx2, hu_eq]
  have hfacet : ∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
        gradPsiDotNormal T ψ e x * avg T (BrokenH1.ofW1p T (TauCeti.Wkp.lowerOrder 1 u)) e x *
          uJump T vB.1 e x ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ integral_eq_zero_of_ae ?_
    have hu : uJump T vB.1 e = 0 := by
      rw [hvB_eq]; exact uJump_ofW1p0_eq_zero T vφ e
    filter_upwards [hu ▸ Lp.coeFn_zero ℝ 2 (T.facetMeasure e)] with x hx
    simp only [hx, Pi.zero_apply, mul_zero]
  have hibp := setIntegral_broken_advection_ofW1p_eq T ψ (TauCeti.Wkp.lowerOrder 1 u) vB
  have hdom : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (⟪gradWkp ψ x, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) x⟫_ℝ +
          laplacianWkp ψ x * TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 u) x) *
          BrokenH1.globalL2 T vB.1 x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
          laplacianWkp ψ x * TauCeti.W1p.value u1 x) * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    refine integral_congr_ae (hglob_φ.mono fun x hx ↦ ?_)
    dsimp only [u1]; rw [hx, hu_eq]
  simp_rw [hcell]
  linarith

/-- Strong-form identification on `Ω` from the temporal semi-discretization `\eqref{eq:dd-semi}`
whenever `u ∈ H²(Ω) ∩ H¹₀(Ω)`:
`u - τ (Δu + ∇ψ · ∇u + (Δψ) u) = u_prev` a.e. on `Ω`. -/
theorem strong_ae_eq_of_cA_eq (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ : ℝ)
    (u : TauCeti.Wkp volume Ω 2 2) (uH10 : TauCeti.W1p0 volume Ω 2)
    (hu_eq : (uH10 : TauCeti.W1p volume Ω 2) = TauCeti.Wkp.lowerOrder 1 u)
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hsol : ∀ v : TauCeti.W1p0 volume Ω 2,
      cA ψ τ uH10 v = ⟪u_prev, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.W1p.value (uH10 : TauCeti.W1p volume Ω 2) x -
        τ * (laplacianWkp2 u x +
          ⟪gradWkp ψ x, TauCeti.W1p.gradient (uH10 : TauCeti.W1p volume Ω 2) x⟫_ℝ +
          laplacianWkp ψ x * TauCeti.W1p.value (uH10 : TauCeti.W1p volume Ω 2) x) =
        u_prev x := by
  have _ := T.isFiniteMeasure_domain
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let u1 := (uH10 : TauCeti.W1p volume Ω 2)
  let r : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    TauCeti.W1p.value u1 x -
      τ * (laplacianWkp2 u x + ⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
        laplacianWkp ψ x * TauCeti.W1p.value u1 x) - u_prev x
  have hmem_u : MemLp (TauCeti.W1p.value u1) 2 μΩ := Lp.memLp _
  have hmem_lap2 : MemLp (laplacianWkp2 u) 2 μΩ := memLp_laplacianWkp2 u
  have hmem_adv : MemLp (fun x ↦ ⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ) 2 μΩ := by
    refine (Lp.memLp (TauCeti.W1p.gradient u1)).of_le_mul (c := ‖gradWkp ψ‖)
      ((Lp.aestronglyMeasurable (gradWkp ψ)).inner
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u1))) ?_
    filter_upwards [ae_norm_gradWkp_le ψ] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hmem_div : MemLp (fun x ↦ laplacianWkp ψ x * TauCeti.W1p.value u1 x) 2 μΩ := by
    refine hmem_u.of_le_mul (c := laplacianLinfNorm ψ)
      ((memLp_laplacianWkp ψ).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (TauCeti.W1p.value u1))) ?_
    filter_upwards [laplacianWkp_ae_le_on_dom ψ] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, laplacianLinfNorm_def]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hmem_r : MemLp r 2 μΩ :=
    ((hmem_u.sub (((hmem_lap2.add hmem_adv).add hmem_div).const_mul τ)).sub
      (Lp.memLp u_prev)).ae_eq (Eventually.of_forall fun _ ↦ rfl)
  have hint_r : IntegrableOn r (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    hmem_r.integrable one_le_two
  have h0 : ∀ᵐ x ∂μΩ, r x = 0 := by
    refine (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
      (Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hint_r.locallyIntegrableOn
        fun g hg hsupp htsupp ↦ ?_)
    let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hsupp, htsupp⟩
    let vφ : TauCeti.W1p0 volume Ω 2 :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    have hval_φ : TauCeti.W1p.value (vφ : TauCeti.W1p volume Ω 2) =ᵐ[μΩ] g :=
      TauCeti.W1p.value_ofTestFunctionₗ_ae φ
    have hA_eq := formA_testFunction_eq T u uH10 hu_eq φ
    have hB_eq := formB_testFunction_eq T ψ u uH10 hu_eq φ
    have hsol_φ := hsol vφ
    rw [cA_def, L2.inner_def, L2.inner_def] at hsol_φ
    have hL2_u : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪TauCeti.W1p.value u1 x, TauCeti.W1p.value (vφ : TauCeti.W1p volume Ω 2) x⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), TauCeti.W1p.value u1 x * g x := by
      refine integral_congr_ae (hval_φ.mono fun x hx ↦ ?_)
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm, hx]
    have hL2_p : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪u_prev x, TauCeti.W1p.value (vφ : TauCeti.W1p volume Ω 2) x⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), u_prev x * g x := by
      refine integral_congr_ae (hval_φ.mono fun x hx ↦ ?_)
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm, hx]
    obtain ⟨Mg, hMg⟩ := hg.continuous.bounded_above_of_compact_support hsupp
    have hg_bdd : ∀ x, ‖g x‖ ≤ Mg := fun x ↦ by rw [Real.norm_eq_abs]; exact hMg x
    have hg_meas : AEStronglyMeasurable g μΩ := hg.continuous.aestronglyMeasurable
    have h_gr_zero : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * r x = 0 := by
      have hi1 : Integrable (fun x ↦ g x * TauCeti.W1p.value u1 x) μΩ :=
        (hmem_u.integrable one_le_two).bdd_mul hg_meas (Eventually.of_forall hg_bdd)
      have hi2 : Integrable (fun x ↦ g x * laplacianWkp2 u x) μΩ :=
        (hmem_lap2.integrable one_le_two).bdd_mul hg_meas (Eventually.of_forall hg_bdd)
      have hi3 : Integrable (fun x ↦ g x * (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
          laplacianWkp ψ x * TauCeti.W1p.value u1 x)) μΩ :=
        ((hmem_adv.add hmem_div).integrable one_le_two).bdd_mul hg_meas
          (Eventually.of_forall hg_bdd)
      have hi4 : Integrable (fun x ↦ g x * u_prev x) μΩ :=
        ((Lp.memLp u_prev).integrable one_le_two).bdd_mul hg_meas (Eventually.of_forall hg_bdd)
      have hcomb : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * r x =
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * TauCeti.W1p.value u1 x) -
            τ * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * laplacianWkp2 u x) +
              (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x *
                (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
                  laplacianWkp ψ x * TauCeti.W1p.value u1 x))) -
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * u_prev x) := by
        dsimp only [μΩ] at hi1 hi2 hi3 hi4
        have hi23 : Integrable (fun x ↦ τ * (g x * laplacianWkp2 u x +
            g x * (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
              laplacianWkp ψ x * TauCeti.W1p.value u1 x)))
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
          (hi2.add hi3).const_mul τ
        calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * r x
            = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                (g x * TauCeti.W1p.value u1 x - τ * (g x * laplacianWkp2 u x +
                  g x * (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
                    laplacianWkp ψ x * TauCeti.W1p.value u1 x))) -
                  g x * u_prev x := by
              refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
              dsimp only [r]; ring
          _ = (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * TauCeti.W1p.value u1 x -
                τ * (g x * laplacianWkp2 u x +
                  g x * (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
                    laplacianWkp ψ x * TauCeti.W1p.value u1 x))) -
                ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * u_prev x :=
              integral_sub (hi1.sub hi23) hi4
          _ = ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * TauCeti.W1p.value u1 x) -
                ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                  τ * (g x * laplacianWkp2 u x +
                    g x * (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
                      laplacianWkp ψ x * TauCeti.W1p.value u1 x))) -
                ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * u_prev x := by
              rw [integral_sub hi1 hi23]
          _ = _ := by
              rw [integral_const_mul, integral_add hi2 hi3]
      have heq1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * TauCeti.W1p.value u1 x) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), TauCeti.W1p.value u1 x * g x :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
      have heq2 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * laplacianWkp2 u x) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp2 u x * g x :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
      have heq3 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x *
            (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
              laplacianWkp ψ x * TauCeti.W1p.value u1 x)) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
              laplacianWkp ψ x * TauCeti.W1p.value u1 x) * g x :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
      have heq4 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * u_prev x) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), u_prev x * g x :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
      rw [hL2_u, hL2_p] at hsol_φ
      have hA_eq' : formA uH10 vφ =
          -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp2 u x * g x := hA_eq
      have hB_eq' : formB ψ uH10 vφ =
          -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
              laplacianWkp ψ x * TauCeti.W1p.value u1 x) * g x := hB_eq
      rw [hA_eq', hB_eq'] at hsol_φ
      rw [hcomb, heq1, heq2, heq3, heq4]
      linarith
    have hfull : ∫ x, g x • r x = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * r x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      · refine setIntegral_congr_fun Ω.isOpen.measurableSet fun _ _ ↦ smul_eq_mul _ _
      · intro x hx
        have hx_not : x ∉ tsupport g := fun h ↦ hx (htsupp h)
        rw [image_eq_zero_of_notMem_tsupport hx_not, zero_smul]
    exact hfull.trans h_gr_zero
  filter_upwards [h0] with x hx
  dsimp only [r] at hx
  linarith

/-- **Consistency `\eqref{eq:bilinear-form-consistency}`**: if `u ∈ H²(Ω) ∩ H¹₀(Ω)` solves
`\eqref{eq:dd-semi}` with right-hand side `u_prev`, then
`𝒜_h(u, v_h) = ⟨u_prev, v_h⟩_{L²(Ω)}` for all `v_h ∈ 𝕍_p`. -/
theorem cAh_consistent_of_Wkp {p : ℕ} (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ)
    (u : TauCeti.Wkp volume Ω 2 2) (uH10 : TauCeti.W1p0 volume Ω 2)
    (hu_eq : (uH10 : TauCeti.W1p volume Ω 2) = TauCeti.Wkp.lowerOrder 1 u)
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hsol : ∀ v : TauCeti.W1p0 volume Ω 2,
      cA ψ τ uH10 v = ⟪u_prev, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ)
    (v_h : DGSpace T p) :
    cAh T ψ τ σ μ (BrokenH2.ofWkp T u) (DGSpace.toBrokenH2 T p v_h) =
      ⟪u_prev, BrokenH1.globalL2 T v_h.toBrokenH1⟫_ℝ := by
  have _ := T.isFiniteMeasure_domain
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let u1 := (uH10 : TauCeti.W1p volume Ω 2)
  let u1_raw := TauCeti.Wkp.lowerOrder 1 u
  have hah_eq : formAh T σ (BrokenH2.ofWkp T u) (DGSpace.toBrokenH2 T p v_h) =
      - ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        laplacianWkp2 u x * BrokenH1.globalL2 T v_h.toBrokenH1 x := by
    rw [formAh_def, DGSpace.toBrokenH1_toBrokenH2, BrokenH2.toBrokenH1_ofWkp]
    have hfac : ∑ e : ↥T.mesh.interiorFaces,
        (∫ x in T.interiorFacetSet e,
            ⟪jumpVec T (BrokenH1.ofW1p T u1_raw) e x,
              avgGrad T (DGSpace.toBrokenH2 T p v_h) e x⟫_ℝ
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] +
          ∫ x in T.interiorFacetSet e,
            ⟪jumpVec T v_h.toBrokenH1 e x, avgGrad T (BrokenH2.ofWkp T u) e x⟫_ℝ
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] -
          (σ / T.facetMeshSize e) * ∫ x in T.interiorFacetSet e,
            ⟪jumpVec T (BrokenH1.ofW1p T u1_raw) e x, jumpVec T v_h.toBrokenH1 e x⟫_ℝ
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) =
        ∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
          ⟪jumpVec T v_h.toBrokenH1 e x, avgGrad T (BrokenH2.ofWkp T u) e x⟫_ℝ
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hj0 : (jumpVec T (BrokenH1.ofW1p T u1_raw) e : EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)) =ᵐ[T.facetMeasure e] 0 := by
        rw [jumpVec_ofW1p_eq_zero T u1_raw e]; exact Lp.coeFn_zero _ _ _
      have ht1 : ∫ x in T.interiorFacetSet e, ⟪jumpVec T (BrokenH1.ofW1p T u1_raw) e x,
            avgGrad T (DGSpace.toBrokenH2 T p v_h) e x⟫_ℝ
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] = 0 :=
        integral_eq_zero_of_ae (hj0.mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.zero_apply, inner_zero_left]; rfl)
      have ht3 : ∫ x in T.interiorFacetSet e, ⟪jumpVec T (BrokenH1.ofW1p T u1_raw) e x,
            jumpVec T v_h.toBrokenH1 e x⟫_ℝ
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] = 0 :=
        integral_eq_zero_of_ae (hj0.mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.zero_apply, inner_zero_left]; rfl)
      rw [ht1, ht3, zero_add, mul_zero, sub_zero]
    rw [hfac, ← BrokenH2.toBrokenH1_ofWkp T u]
    have hibp := setIntegral_broken_diffusion_h2_eq T u (DGSpace.toBrokenH10 T v_h)
    simpa only [DGSpace.toBrokenH10_coe] using hibp
  have hbh_eq : formBh T ψ μ (BrokenH2.toBrokenH1 T (BrokenH2.ofWkp T u)) v_h.toBrokenH1 =
      - ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
          laplacianWkp ψ x * TauCeti.W1p.value u1 x) *
          BrokenH1.globalL2 T v_h.toBrokenH1 x := by
    rw [formBh_def, BrokenH2.toBrokenH1_ofWkp]
    have hfac : ∑ e : ↥T.mesh.interiorFaces,
        (∫ x in T.interiorFacetSet e,
            gradPsiDotNormal T ψ e x * avg T (BrokenH1.ofW1p T u1_raw) e x *
              uJump T v_h.toBrokenH1 e x
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] -
          (μ / 2) * ∫ x in T.interiorFacetSet e,
            |gradPsiDotNormal T ψ e x| * uJump T (BrokenH1.ofW1p T u1_raw) e x *
              uJump T v_h.toBrokenH1 e x
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) =
        ∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
          gradPsiDotNormal T ψ e x * avg T (BrokenH1.ofW1p T u1_raw) e x *
            uJump T v_h.toBrokenH1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hj0 : (uJump T (BrokenH1.ofW1p T u1_raw) e : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          T.facetMeasure e] 0 := by
        rw [uJump_ofW1p_eq_zero T u1_raw e]; exact Lp.coeFn_zero _ _ _
      have ht2 : ∫ x in T.interiorFacetSet e,
            |gradPsiDotNormal T ψ e x| * uJump T (BrokenH1.ofW1p T u1_raw) e x *
              uJump T v_h.toBrokenH1 e x
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] = 0 :=
        integral_eq_zero_of_ae (hj0.mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.zero_apply, mul_zero, zero_mul])
      rw [ht2, mul_zero, sub_zero]
    rw [hfac]
    have hibp := setIntegral_broken_advection_ofW1p_eq T ψ u1_raw (DGSpace.toBrokenH10 T v_h)
    dsimp only [u1_raw, u1] at hibp ⊢
    rw [hu_eq]
    simpa only [DGSpace.toBrokenH10_coe] using hibp
  rw [cAh_def, DGSpace.toBrokenH1_toBrokenH2, hah_eq, hbh_eq, BrokenH2.toBrokenH1_ofWkp, ← hu_eq,
    BrokenH1.globalL2_ofW1p]
  have hmem_lap2 : MemLp (laplacianWkp2 u) 2 μΩ := memLp_laplacianWkp2 u
  have hmem_adv : MemLp (fun x ↦ ⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ) 2 μΩ := by
    refine (Lp.memLp (TauCeti.W1p.gradient u1)).of_le_mul (c := ‖gradWkp ψ‖)
      ((Lp.aestronglyMeasurable (gradWkp ψ)).inner
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u1))) ?_
    filter_upwards [ae_norm_gradWkp_le ψ] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hmem_div : MemLp (fun x ↦ laplacianWkp ψ x * TauCeti.W1p.value u1 x) 2 μΩ := by
    refine (Lp.memLp (TauCeti.W1p.value u1)).of_le_mul (c := laplacianLinfNorm ψ)
      ((memLp_laplacianWkp ψ).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (TauCeti.W1p.value u1))) ?_
    filter_upwards [laplacianWkp_ae_le_on_dom ψ] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, laplacianLinfNorm_def]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hmem_vh := Lp.memLp (BrokenH1.globalL2 T v_h.toBrokenH1)
  have hi1 : Integrable
      (fun x ↦ TauCeti.W1p.value u1 x * BrokenH1.globalL2 T v_h.toBrokenH1 x) μΩ :=
    (Lp.memLp (TauCeti.W1p.value u1)).integrable_mul hmem_vh
  have hi2 : Integrable (fun x ↦ laplacianWkp2 u x * BrokenH1.globalL2 T v_h.toBrokenH1 x) μΩ :=
    hmem_lap2.integrable_mul hmem_vh
  have hi3 : Integrable (fun x ↦ (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
      laplacianWkp ψ x * TauCeti.W1p.value u1 x) * BrokenH1.globalL2 T v_h.toBrokenH1 x) μΩ :=
    (hmem_adv.add hmem_div).integrable_mul hmem_vh
  have hL2_1 : ⟪TauCeti.W1p.value u1, BrokenH1.globalL2 T v_h.toBrokenH1⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value u1 x * BrokenH1.globalL2 T v_h.toBrokenH1 x := by
    rw [L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hL2_2 : ⟪u_prev, BrokenH1.globalL2 T v_h.toBrokenH1⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        u_prev x * BrokenH1.globalL2 T v_h.toBrokenH1 x := by
    rw [L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hL2_1, hL2_2]
  have hcomb : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value u1 x * BrokenH1.globalL2 T v_h.toBrokenH1 x) +
      τ * (- (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          laplacianWkp2 u x * BrokenH1.globalL2 T v_h.toBrokenH1 x) +
        - ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
            laplacianWkp ψ x * TauCeti.W1p.value u1 x) *
            BrokenH1.globalL2 T v_h.toBrokenH1 x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (TauCeti.W1p.value u1 x - τ * (laplacianWkp2 u x +
          ⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
          laplacianWkp ψ x * TauCeti.W1p.value u1 x)) *
          BrokenH1.globalL2 T v_h.toBrokenH1 x := by
    dsimp only [μΩ] at hi1 hi2 hi3
    have hi23 : Integrable (fun x ↦ τ *
        (laplacianWkp2 u x * BrokenH1.globalL2 T v_h.toBrokenH1 x +
          (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
            laplacianWkp ψ x * TauCeti.W1p.value u1 x) *
            BrokenH1.globalL2 T v_h.toBrokenH1 x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      (hi2.add hi3).const_mul τ
    have hsplit_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (TauCeti.W1p.value u1 x * BrokenH1.globalL2 T v_h.toBrokenH1 x -
            τ * (laplacianWkp2 u x * BrokenH1.globalL2 T v_h.toBrokenH1 x +
              (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
                laplacianWkp ψ x * TauCeti.W1p.value u1 x) *
                BrokenH1.globalL2 T v_h.toBrokenH1 x)) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            TauCeti.W1p.value u1 x * BrokenH1.globalL2 T v_h.toBrokenH1 x) -
          τ * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              laplacianWkp2 u x * BrokenH1.globalL2 T v_h.toBrokenH1 x) +
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
                laplacianWkp ψ x * TauCeti.W1p.value u1 x) *
                BrokenH1.globalL2 T v_h.toBrokenH1 x) := by
      rw [integral_sub hi1 hi23, integral_const_mul, integral_add hi2 hi3]
    calc (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.W1p.value u1 x * BrokenH1.globalL2 T v_h.toBrokenH1 x) +
        τ * (-(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            laplacianWkp2 u x * BrokenH1.globalL2 T v_h.toBrokenH1 x) +
          -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
              laplacianWkp ψ x * TauCeti.W1p.value u1 x) *
              BrokenH1.globalL2 T v_h.toBrokenH1 x)
        = (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            TauCeti.W1p.value u1 x * BrokenH1.globalL2 T v_h.toBrokenH1 x) -
          τ * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              laplacianWkp2 u x * BrokenH1.globalL2 T v_h.toBrokenH1 x) +
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
                laplacianWkp ψ x * TauCeti.W1p.value u1 x) *
                BrokenH1.globalL2 T v_h.toBrokenH1 x) := by ring
      _ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (TauCeti.W1p.value u1 x * BrokenH1.globalL2 T v_h.toBrokenH1 x -
              τ * (laplacianWkp2 u x * BrokenH1.globalL2 T v_h.toBrokenH1 x +
                (⟪gradWkp ψ x, TauCeti.W1p.gradient u1 x⟫_ℝ +
                  laplacianWkp ψ x * TauCeti.W1p.value u1 x) *
                  BrokenH1.globalL2 T v_h.toBrokenH1 x)) :=
          hsplit_int.symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  rw [hcomb]
  exact integral_congr_ae ((strong_ae_eq_of_cA_eq T ψ τ u uH10 hu_eq u_prev hsol).mono fun x hx ↦ by
    dsimp only; rw [hx])

/-- **Lemma `lem:Galerkin-orthog` (Consistency of `𝒜_h`)**: if `u ∈ H²(Ω) ∩ H¹₀(Ω)` solves
`\eqref{eq:dd-semi}` with right-hand side `u_prev ∈ L²(Ω)` and `u_h ∈ 𝕍_p` solves
`\eqref{eq:dg-disc}` with `u_h_prev ∈ 𝕍_p`, then
`𝒜_h(u - u_h, v_h) = ⟨u_prev - u_h_prev, v_h⟩_{L²(Ω)}` for all `v_h ∈ 𝕍_p`. -/
theorem dg_galerkin_orthogonality {p : ℕ} (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ)
    (u : TauCeti.Wkp volume Ω 2 2) (uH10 : TauCeti.W1p0 volume Ω 2)
    (hu_eq : (uH10 : TauCeti.W1p volume Ω 2) = TauCeti.Wkp.lowerOrder 1 u)
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hsol_semi : ∀ v : TauCeti.W1p0 volume Ω 2,
      cA ψ τ uH10 v = ⟪u_prev, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ)
    (u_h u_h_prev : DGSpace T p)
    (hsol_dg : ∀ v : DGSpace T p,
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p u_h) (DGSpace.toBrokenH2 T p v) =
        ⟪BrokenH1.globalL2 T u_h_prev.toBrokenH1, BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ)
    (v_h : DGSpace T p) :
    cAh T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p u_h) (DGSpace.toBrokenH2 T p v_h) =
      ⟪u_prev - BrokenH1.globalL2 T u_h_prev.toBrokenH1,
        BrokenH1.globalL2 T v_h.toBrokenH1⟫_ℝ := by
  rw [cAh_sub_left, cAh_consistent_of_Wkp T ψ τ σ μ u uH10 hu_eq u_prev hsol_semi v_h,
    hsol_dg v_h, inner_sub_left]

/-- **Repaired Lemma `lem:Strang-type-lemma`**: a priori energy-norm error bound with
`dgStarAugNorm` on the approximation error `u^n - w_h ∈ H²(𝒯)`. -/
theorem dg_strang_lemma {p : ℕ} (ψ : TauCeti.Wkp volume Ω ⊤ 2) {τ σ μ c_A C_b : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A) (hCb : 0 ≤ C_b)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (hbd : ∀ (w : BrokenH2 T) (v : DGSpace T p),
      |cAh T ψ τ σ μ w (DGSpace.toBrokenH2 T p v)| ≤
        C_b * dgStarAugNorm T ψ τ σ μ w * dgEnergyNorm T ψ τ σ μ v.toBrokenH1)
    (u : TauCeti.Wkp volume Ω 2 2) (uH10 : TauCeti.W1p0 volume Ω 2)
    (hu_eq : (uH10 : TauCeti.W1p volume Ω 2) = TauCeti.Wkp.lowerOrder 1 u)
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hsol_semi : ∀ v : TauCeti.W1p0 volume Ω 2,
      cA ψ τ uH10 v = ⟪u_prev, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ)
    (u_h u_h_prev : DGSpace T p)
    (hsol_dg : ∀ v : DGSpace T p,
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p u_h) (DGSpace.toBrokenH2 T p v) =
        ⟪BrokenH1.globalL2 T u_h_prev.toBrokenH1, BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ) :
    dgEnergyNorm T ψ τ σ μ (BrokenH1.ofW1p T (TauCeti.Wkp.lowerOrder 1 u) - u_h.toBrokenH1) ≤
      (1 + C_b / c_A) * (⨅ w_h : DGSpace T p,
        dgStarAugNorm T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h)) +
      (1 / c_A) * (⨆ v_h : DGSpace T p,
        ⟪u_prev - BrokenH1.globalL2 T u_h_prev.toBrokenH1, BrokenH1.globalL2 T v_h.toBrokenH1⟫_ℝ /
          dgEnergyNorm T ψ τ σ μ v_h.toBrokenH1) := by
  let errPrev := u_prev - BrokenH1.globalL2 T u_h_prev.toBrokenH1
  let supTerm : ℝ := ⨆ v_h : DGSpace T p,
    ⟪errPrev, BrokenH1.globalL2 T v_h.toBrokenH1⟫_ℝ / dgEnergyNorm T ψ τ σ μ v_h.toBrokenH1
  have hsup_bdd : BddAbove (Set.range fun v_h : DGSpace T p ↦
      ⟪errPrev, BrokenH1.globalL2 T v_h.toBrokenH1⟫_ℝ / dgEnergyNorm T ψ τ σ μ v_h.toBrokenH1) := by
    refine ⟨‖errPrev‖, ?_⟩
    rintro _ ⟨v_h, rfl⟩
    have hL2 : ‖BrokenH1.globalL2 T v_h.toBrokenH1‖ ≤ dgEnergyNorm T ψ τ σ μ v_h.toBrokenH1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), dgEnergyNorm_def, dgEnergyNormSq_def, norm_globalL2_sq]
      refine Real.sqrt_le_sqrt ?_
      have h1 : 0 ≤ τ * sipNormSq T σ v_h.toBrokenH1 := mul_nonneg hτ (sipNormSq_nonneg T hσ _)
      have h2 : 0 ≤ (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
          ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T v_h.toBrokenH1 e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
      linarith
    by_cases hzero : dgEnergyNorm T ψ τ σ μ v_h.toBrokenH1 = 0
    · dsimp only; rw [hzero, div_zero]; exact norm_nonneg _
    · have hpos : 0 < dgEnergyNorm T ψ τ σ μ v_h.toBrokenH1 :=
        lt_of_le_of_ne (dgEnergyNorm_nonneg T ψ τ σ μ v_h.toBrokenH1) (Ne.symm hzero)
      rw [div_le_iff₀ hpos]
      calc ⟪errPrev, BrokenH1.globalL2 T v_h.toBrokenH1⟫_ℝ
          ≤ |⟪errPrev, BrokenH1.globalL2 T v_h.toBrokenH1⟫_ℝ| := le_abs_self _
        _ ≤ ‖errPrev‖ * ‖BrokenH1.globalL2 T v_h.toBrokenH1‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖errPrev‖ * dgEnergyNorm T ψ τ σ μ v_h.toBrokenH1 :=
            mul_le_mul_of_nonneg_left hL2 (norm_nonneg _)
  have hsup_nn : 0 ≤ supTerm := by
    have h0 := le_ciSup hsup_bdd (0 : DGSpace T p)
    simpa only [DGSpace.toBrokenH1_zero, BrokenH1.globalL2_zero, inner_zero_right, zero_div]
      using h0
  have hpt : ∀ w_h : DGSpace T p,
      dgEnergyNorm T ψ τ σ μ (BrokenH1.ofW1p T (TauCeti.Wkp.lowerOrder 1 u) - u_h.toBrokenH1) ≤
        (1 + C_b / c_A) *
            dgStarAugNorm T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h) +
          (1 / c_A) * supTerm := by
    intro w_h
    have hsplit : BrokenH1.ofW1p T (TauCeti.Wkp.lowerOrder 1 u) - u_h.toBrokenH1 =
        (BrokenH1.ofW1p T (TauCeti.Wkp.lowerOrder 1 u) - w_h.toBrokenH1) +
          (w_h - u_h).toBrokenH1 := by
      rw [DGSpace.toBrokenH1_sub]; abel
    have htri := (congrArg (dgEnergyNorm T ψ τ σ μ) hsplit).trans_le
      (dgEnergyNorm_add_le T ψ hτ hσ hμ _ _)
    have hfirst : dgEnergyNorm T ψ τ σ μ
          (BrokenH1.ofW1p T (TauCeti.Wkp.lowerOrder 1 u) - w_h.toBrokenH1) ≤
        dgStarAugNorm T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h) := by
      have heq : BrokenH1.ofW1p T (TauCeti.Wkp.lowerOrder 1 u) - w_h.toBrokenH1 =
          BrokenH2.toBrokenH1 T (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h) := by
        rw [BrokenH2.toBrokenH1_sub, BrokenH2.toBrokenH1_ofWkp, DGSpace.toBrokenH1_toBrokenH2]
      rw [heq]
      exact (dgEnergyNorm_le_dgStarNorm T ψ hτ σ μ _).trans
        (dgStarNorm_le_dgStarAugNorm T ψ hτ σ μ _)
    have hsecond : dgEnergyNorm T ψ τ σ μ (w_h - u_h).toBrokenH1 ≤
        (C_b / c_A) * dgStarAugNorm T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h) +
          (1 / c_A) * supTerm := by
      set e := w_h - u_h
      by_cases he : e = 0
      · rw [he, DGSpace.toBrokenH1_zero, (dgEnergyNorm_zero_iff T ψ hτ hσ hμ 0).mpr rfl]
        exact add_nonneg (mul_nonneg (div_nonneg hCb hcA.le) (dgStarAugNorm_nonneg T ψ τ σ μ _))
          (mul_nonneg (div_nonneg one_pos.le hcA.le) hsup_nn)
      · have he1 : e.toBrokenH1 ≠ 0 := fun h ↦ he (DGSpace.ext T (by simpa using h))
        have hpos : 0 < dgEnergyNorm T ψ τ σ μ e.toBrokenH1 :=
          lt_of_le_of_ne (dgEnergyNorm_nonneg T ψ τ σ μ e.toBrokenH1)
            fun h ↦ he1 ((dgEnergyNorm_zero_iff T ψ hτ hσ hμ e.toBrokenH1).mp h.symm)
        have hco : c_A * dgEnergyNorm T ψ τ σ μ e.toBrokenH1 ^ 2 ≤
            cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p e) (DGSpace.toBrokenH2 T p e) := by
          rw [dgEnergyNorm_def, Real.sq_sqrt (dgEnergyNormSq_nonneg T ψ hτ hσ hμ e.toBrokenH1)]
          exact hcoerc e
        have hsplitA : cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p e) (DGSpace.toBrokenH2 T p e) =
            cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w_h - BrokenH2.ofWkp T u)
              (DGSpace.toBrokenH2 T p e) +
            cAh T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p u_h)
              (DGSpace.toBrokenH2 T p e) := by
          have hsub : (DGSpace.toBrokenH2 T p w_h - BrokenH2.ofWkp T u) +
              (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p u_h) = DGSpace.toBrokenH2 T p e := by
            dsimp only [e]; rw [map_sub]; abel
          have h1 := congrArg (fun x ↦ cAh T ψ τ σ μ x (DGSpace.toBrokenH2 T p e)) hsub.symm
          have hm := congrArg (fun L ↦ L (DGSpace.toBrokenH2 T p e))
            ((cAhBrokenBilLM T ψ τ σ μ).map_add
              (DGSpace.toBrokenH2 T p w_h - BrokenH2.ofWkp T u)
              (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p u_h))
          exact h1.trans (by simpa only [cAhBrokenBilLM_apply, LinearMap.add_apply] using hm)
        have horth := dg_galerkin_orthogonality T ψ τ σ μ u uH10 hu_eq u_prev hsol_semi
          u_h u_h_prev hsol_dg e
        have hbd1 : cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w_h - BrokenH2.ofWkp T u)
            (DGSpace.toBrokenH2 T p e) ≤
            C_b * dgStarAugNorm T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h) *
              dgEnergyNorm T ψ τ σ μ e.toBrokenH1 := by
          have hneg : DGSpace.toBrokenH2 T p w_h - BrokenH2.ofWkp T u =
              -(BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h) := by abel
          refine (le_abs_self _).trans ((hbd _ e).trans_eq ?_)
          rw [hneg, dgStarAugNorm_neg]
        have hbd2 : ⟪errPrev, BrokenH1.globalL2 T e.toBrokenH1⟫_ℝ ≤
            supTerm * dgEnergyNorm T ψ τ σ μ e.toBrokenH1 := by
          have hsup := le_ciSup hsup_bdd e
          exact (div_le_iff₀ hpos).mp hsup
        have hcomb : c_A * dgEnergyNorm T ψ τ σ μ e.toBrokenH1 ^ 2 ≤
            (C_b * dgStarAugNorm T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h) +
              supTerm) * dgEnergyNorm T ψ τ σ μ e.toBrokenH1 := by
          linarith
        have hdiv := (mul_le_mul_iff_of_pos_right hpos).mp (by
          calc c_A * dgEnergyNorm T ψ τ σ μ e.toBrokenH1 * dgEnergyNorm T ψ τ σ μ e.toBrokenH1
              = c_A * dgEnergyNorm T ψ τ σ μ e.toBrokenH1 ^ 2 := by ring
            _ ≤ (C_b * dgStarAugNorm T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h) +
                supTerm) * dgEnergyNorm T ψ τ σ μ e.toBrokenH1 := hcomb)
        have hdiv' : dgEnergyNorm T ψ τ σ μ e.toBrokenH1 ≤
            (C_b * dgStarAugNorm T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h) +
              supTerm) / c_A := (le_div_iff₀ hcA).mpr (by linarith)
        exact hdiv'.trans_eq (by ring)
    linarith
  have h1c : 0 ≤ 1 + C_b / c_A := add_nonneg zero_le_one (div_nonneg hCb hcA.le)
  by_cases h1c0 : 1 + C_b / c_A = 0
  · exfalso; have := div_nonneg hCb hcA.le; linarith
  · have h1c_pos : 0 < 1 + C_b / c_A := lt_of_le_of_ne h1c (Ne.symm h1c0)
    have hinf_pt : ∀ w_h : DGSpace T p,
        (dgEnergyNorm T ψ τ σ μ (BrokenH1.ofW1p T (TauCeti.Wkp.lowerOrder 1 u) - u_h.toBrokenH1) -
          (1 / c_A) * supTerm) / (1 + C_b / c_A) ≤
          dgStarAugNorm T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h) := by
      intro w_h
      rw [div_le_iff₀ h1c_pos]
      linarith [hpt w_h]
    have hinf := le_ciInf hinf_pt
    have hfin := (div_le_iff₀ h1c_pos).mp hinf
    linarith

end ConsistencyAndStrang

end Papers.arxiv_2410_05040

end
