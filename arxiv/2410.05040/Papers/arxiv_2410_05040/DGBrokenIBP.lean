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

public import Papers.arxiv_2410_05040.DGEmbeddings
public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetRegularity

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Broken-Sobolev Facet Integration by Parts and Diffusion Consistency

Develops the broken-Sobolev integration-by-parts and diffusion consistency identities needed for
Section 4 (`sec:dg-disc`) of Barrenechea, Pryer, and Trenam (`arXiv:2410.05040`):

* `setIntegral_cell_dirGrad_mul_value_add_mul_dirGrad`: cellwise bilinear facet IBP on
  `W^{1,2}(K) × W^{1,2}(K)` for any direction `v ∈ ℝ^d`.
* `sum_cells_facets_eq_interior`, `sum_inner_single_adjoint_eq_trace`: face reindexing and
  trace-adjoint formulas across conforming meshes.
* `laplacianWkp2`, `memLp_laplacianWkp2`, `setIntegral_cell_diffusion_ibp`, and
  `setIntegral_broken_diffusion_h2_eq`: broken SIP diffusion consistency for `u ∈ H²(Ω)` and
  `v ∈ BrokenH10 T`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_05040

/-! ### 1. Cellwise Bilinear Facet Integration by Parts -/

section CellFacetIBP

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}

private lemma norm_value_w1p_le {U : Opens (EuclideanSpace ℝ (Fin d))}
    (w : TauCeti.W1p volume U 2) : ‖TauCeti.W1p.value w‖ ≤ ‖w‖ := by
  have hsq : ‖TauCeti.W1p.value w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    linarith [sq_nonneg ‖TauCeti.W1p.gradient w‖]
  nlinarith [norm_nonneg (TauCeti.W1p.value w), norm_nonneg w]

private lemma norm_gradient_w1p_le {U : Opens (EuclideanSpace ℝ (Fin d))}
    (w : TauCeti.W1p volume U 2) : ‖TauCeti.W1p.gradient w‖ ≤ ‖w‖ := by
  have hsq : ‖TauCeti.W1p.gradient w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    linarith [sq_nonneg ‖TauCeti.W1p.value w‖]
  nlinarith [norm_nonneg (TauCeti.W1p.gradient w), norm_nonneg w]

private def cellDirGradL (T : PolyhedralMesh Ω Cell Face) (K : Cell)
    (v : EuclideanSpace ℝ (Fin d)) :
    TauCeti.W1p volume (T.cellDomain K) 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) :=
  ((innerSL ℝ v).compLpL 2
    (volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))))).comp
    TauCeti.W1p.gradientL

private lemma cellDirGradL_ae (T : PolyhedralMesh Ω Cell Face) (K : Cell)
    (v : EuclideanSpace ℝ (Fin d)) (w : TauCeti.W1p volume (T.cellDomain K) 2) :
    (cellDirGradL T K v w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ⟪v, TauCeti.W1p.gradient w x⟫_ℝ := by
  filter_upwards [(innerSL ℝ v).coeFn_compLpL (p := 2) (TauCeti.W1p.gradient w)] with x hx
  rw [cellDirGradL, ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply, hx,
    innerSL_apply_apply]

private lemma cellDirGrad_ibp_testFunction (T : PolyhedralMesh Ω Cell Face) (K : Cell)
    (v : EuclideanSpace ℝ (Fin d)) (u : TauCeti.W1p volume (T.cellDomain K) 2)
    (φ : 𝓓(⊤, ℝ)) :
    ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        (⟪v, TauCeti.W1p.gradient
              (TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
                (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) x⟫_ℝ * TauCeti.W1p.value u x +
          TauCeti.W1p.value
              (TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
                (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) x *
            ⟪v, TauCeti.W1p.gradient u x⟫_ℝ) =
      ∑ i : ↥(T.mesh.cellFaces K),
        ⟪v, T.cellNormal K i⟫_ℝ *
          ∫ x in T.cellFacetSet K i,
            (T.cellFacetTraceL K i
                (TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
                  (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) x) *
              (T.cellFacetTraceL K i u x)
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, T.hd⟩ 1, fun h ↦ by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, T.hd⟩) h
      simp at h0⟩⟩
  let zφ := TauCeti.W1p.restrictL (le_top : T.cellDomain K ≤ ⊤)
    (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hz_val : TauCeti.W1p.value zφ =ᵐ[
      volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
      (le_top : T.cellDomain K ≤ ⊤) φ
  have hz_grad : TauCeti.W1p.gradient zφ =ᵐ[
      volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
      ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    refine (TauCeti.W1p.gradient_restrictL_ae (le_top : T.cellDomain K ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)).trans ?_
    refine ae_restrict_of_ae_restrict_of_subset (subset_univ _) ?_
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
  have hibp := TauCeti.W1p.setIntegral_openPolyhedron_fderiv_mul_value_add_mul_inner_gradient
    (p := 2) ENNReal.ofNat_ne_top (T.cellNormal_norm K) (T.cellNormal_pairwise K)
    (T.cellDomain_bdd K) u (φ.contDiff.of_le (by simp)) v
  have hlhs_φ :
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          (⟪v, TauCeti.W1p.gradient zφ x⟫_ℝ * TauCeti.W1p.value u x +
            TauCeti.W1p.value zφ x * ⟪v, TauCeti.W1p.gradient u x⟫_ℝ) =
        ∫ x in TauCeti.openPolyhedron (T.cellNormal K) (T.cellThreshold K),
          (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v * TauCeti.W1p.value u x +
            φ x * ⟪v, TauCeti.W1p.gradient u x⟫_ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [hz_val, hz_grad] with x hxv hxg
    have hfv : fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v =
        ⟪v, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ := by
      have hg := ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero x).hasGradientAt
      rw [hg.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [hxv, hxg, hfv]
  rw [hlhs_φ, hibp]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (⟪v, T.cellNormal K i⟫_ℝ * ·) ?_
  have htr_φ := T.cellFacetTraceL_ae_eq_of_continuousOn K i φ.continuous.continuousOn hz_val
  refine integral_congr_ae ?_
  filter_upwards [htr_φ] with x hx
  change φ x * _ = T.cellFacetTraceL K i zφ x * T.cellFacetTraceL K i u x
  rw [hx, T.cellFacetTraceL_def K i]

/-- Cellwise bilinear facet integration by parts on `W^{1,2}(K) × W^{1,2}(K)` for any fixed
direction `v ∈ ℝ^d`. -/
theorem setIntegral_cell_dirGrad_mul_value_add_mul_dirGrad
    (T : PolyhedralMesh Ω Cell Face) (K : Cell) (v : EuclideanSpace ℝ (Fin d))
    (w u : TauCeti.W1p volume (T.cellDomain K) 2) :
    ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        (⟪v, TauCeti.W1p.gradient w x⟫_ℝ * TauCeti.W1p.value u x +
          TauCeti.W1p.value w x * ⟪v, TauCeti.W1p.gradient u x⟫_ℝ) =
      ∑ i : ↥(T.mesh.cellFaces K),
        ⟪v, T.cellNormal K i⟫_ℝ *
          ∫ x in T.cellFacetSet K i,
            (T.cellFacetTraceL K i w x) * (T.cellFacetTraceL K i u x)
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, T.hd⟩ 1, fun h ↦ by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, T.hd⟩) h
      simp at h0⟩⟩
  have hbulk_eq : ∀ z : TauCeti.W1p volume (T.cellDomain K) 2,
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          (⟪v, TauCeti.W1p.gradient z x⟫_ℝ * TauCeti.W1p.value u x +
            TauCeti.W1p.value z x * ⟪v, TauCeti.W1p.gradient u x⟫_ℝ) =
        ⟪cellDirGradL T K v z, TauCeti.W1p.value u⟫_ℝ +
          ⟪TauCeti.W1p.valueL z, cellDirGradL T K v u⟫_ℝ := fun z ↦ by
    have hi₁ : Integrable
        (fun x ↦ ⟪v, TauCeti.W1p.gradient z x⟫_ℝ * TauCeti.W1p.value u x)
        (volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) :=
      ((Lp.memLp (cellDirGradL T K v z)).integrable_mul (Lp.memLp (TauCeti.W1p.value u))).congr
        ((cellDirGradL_ae T K v z).mono fun x hx ↦ by
          change (cellDirGradL T K v z x) * TauCeti.W1p.value u x = _; rw [hx])
    have hi₂ : Integrable
        (fun x ↦ TauCeti.W1p.value z x * ⟪v, TauCeti.W1p.gradient u x⟫_ℝ)
        (volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) :=
      ((Lp.memLp (TauCeti.W1p.value z)).integrable_mul (Lp.memLp (cellDirGradL T K v u))).congr
        ((cellDirGradL_ae T K v u).mono fun x hx ↦ by
          change TauCeti.W1p.value z x * (cellDirGradL T K v u x) = _; rw [hx])
    rw [integral_add hi₁ hi₂, L2.inner_def, L2.inner_def, TauCeti.W1p.valueL_apply]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [cellDirGradL_ae T K v z] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    · refine integral_congr_ae ?_
      filter_upwards [cellDirGradL_ae T K v u] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hrhs_eq : ∀ z : TauCeti.W1p volume (T.cellDomain K) 2,
      (∑ i : ↥(T.mesh.cellFaces K),
        ⟪v, T.cellNormal K i⟫_ℝ *
          ∫ x in T.cellFacetSet K i,
            (T.cellFacetTraceL K i z x) * (T.cellFacetTraceL K i u x)
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) =
      ∑ i : ↥(T.mesh.cellFaces K),
        ⟪v, T.cellNormal K i⟫_ℝ * ⟪T.cellFacetTraceL K i z, T.cellFacetTraceL K i u⟫_ℝ :=
    fun z ↦ Finset.sum_congr rfl fun i _ ↦ congrArg (⟪v, T.cellNormal K i⟫_ℝ * ·) (by
      rw [L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, mul_comm])
  have hlhs_cont : Continuous fun z : TauCeti.W1p volume (T.cellDomain K) 2 ↦
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        (⟪v, TauCeti.W1p.gradient z x⟫_ℝ * TauCeti.W1p.value u x +
          TauCeti.W1p.value z x * ⟪v, TauCeti.W1p.gradient u x⟫_ℝ) := by
    simp_rw [hbulk_eq]
    exact ((cellDirGradL T K v).continuous.inner continuous_const).add
      (TauCeti.W1p.valueL.continuous.inner continuous_const)
  have hrhs_cont : Continuous fun z : TauCeti.W1p volume (T.cellDomain K) 2 ↦
      ∑ i : ↥(T.mesh.cellFaces K),
        ⟪v, T.cellNormal K i⟫_ℝ *
          ∫ x in T.cellFacetSet K i,
            (T.cellFacetTraceL K i z x) * (T.cellFacetTraceL K i u x)
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
    simp_rw [hrhs_eq]
    exact continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((T.cellFacetTraceL K i).continuous.inner continuous_const)
  have hd := TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron (p := 2)
    (ν := T.cellNormal K) (c := T.cellThreshold K) ENNReal.ofNat_ne_top (T.cellDomain_bdd K)
  refine DenseRange.induction_on hd w (isClosed_eq hlhs_cont hrhs_cont) fun φ ↦ ?_
  exact cellDirGrad_ibp_testFunction T K v u φ

end CellFacetIBP

/-! ### 2. Face Reindexing and Broken `H²(Ω)` Diffusion Consistency -/

section BrokenDiffusionIBP

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}

/-- Reindex a boundary-vanishing cell-facet sum as a pair sum over interior facets. -/
theorem sum_cells_facets_eq_interior (T : PolyhedralMesh Ω Cell Face)
    (g : (K : Cell) → ↥(T.mesh.cellFaces K) → ℝ)
    (hbd : ∀ K e (he : e ∈ T.mesh.cellFaces K), e ∈ T.boundaryFaces → g K ⟨e, he⟩ = 0) :
    (∑ K ∈ (@Finset.univ Cell T.fintypeCell),
        ∑ i : ↥(T.mesh.cellFaces K), g K i) =
      ∑ e : ↥T.mesh.interiorFaces,
        (g (T.faceLeft e) (T.leftIdx e) + g (T.faceRight e) (T.rightIdx e)) := by
  classical
  let _ := T.fintypeCell
  let _ := T.decidableEqCell
  let _ := T.fintypeFace
  let _ := T.decidableEqFace
  let G : Face → Cell → ℝ := fun e K ↦ if he : e ∈ T.mesh.cellFaces K then g K ⟨e, he⟩ else 0
  have hcell : ∀ K : Cell,
      (∑ i : ↥(T.mesh.cellFaces K), g K i) =
        ∑ e ∈ Finset.univ, if e ∈ T.mesh.cellFaces K then G e K else 0 := fun K ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← Finset.sum_coe_sort (T.mesh.cellFaces K) (fun e ↦ G e K)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [G, i.2]
  calc (∑ K : Cell, ∑ i : ↥(T.mesh.cellFaces K), g K i)
      = ∑ K : Cell, ∑ e : Face, if e ∈ T.mesh.cellFaces K then G e K else 0 :=
          Finset.sum_congr rfl fun K _ ↦ hcell K
    _ = ∑ e : Face, ∑ K : Cell, if e ∈ T.mesh.cellFaces K then G e K else 0 := Finset.sum_comm
    _ = ∑ e : Face, ∑ K ∈ T.faceCells e, G e K := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext K
          simp [T.mem_faceCells_iff]
    _ = (∑ e ∈ T.mesh.interiorFaces, ∑ K ∈ T.faceCells e, G e K) +
          (∑ e ∈ T.boundaryFaces, ∑ K ∈ T.faceCells e, G e K) := by
          rw [← Finset.sum_union]
          · congr 1
            rw [T.boundaryFaces_def]
            exact (T.mesh.interiorFaces_union_boundaryFaces).symm
          · rw [T.boundaryFaces_def]
            exact T.mesh.disjoint_interiorFaces_boundaryFaces
    _ = ∑ e ∈ T.mesh.interiorFaces, ∑ K ∈ T.faceCells e, G e K := by
          have hbzero : ∑ e ∈ T.boundaryFaces, ∑ K ∈ T.faceCells e, G e K = 0 :=
            Finset.sum_eq_zero fun e hebd ↦ Finset.sum_eq_zero fun K hKe ↦ by
              have heK : e ∈ T.mesh.cellFaces K := (T.mem_faceCells_iff).mp hKe
              simp [G, heK, hbd K e heK hebd]
          rw [hbzero, add_zero]
    _ = ∑ e : ↥T.mesh.interiorFaces, ∑ K ∈ T.faceCells e.1, G e.1 K :=
          (Finset.sum_coe_sort T.mesh.interiorFaces (fun e ↦ ∑ K ∈ T.faceCells e, G e K)).symm
    _ = ∑ e : ↥T.mesh.interiorFaces,
          (g (T.faceLeft e) (T.leftIdx e) + g (T.faceRight e) (T.rightIdx e)) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [T.faceCells_interior_eq_pair e,
            Finset.sum_pair (T.faceLeft_ne_faceRight e)]
          simp only [G, dite_eq_left (T.faceLeft_mem_cellFaces e),
            dite_eq_left (T.faceRight_mem_cellFaces e)]

/-- Basis inner-product expansion for the trace of a continuous linear endomorphism. -/
theorem sum_inner_single_adjoint_eq_trace
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ),
        ContinuousLinearMap.adjoint A (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (A : _ →ₗ[ℝ] _) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis (A : _ →ₗ[ℝ] _), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, b.repr_apply_apply]
  have hbj : b j = EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [b, EuclideanSpace.basisFun_apply]
  rw [hbj, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  rfl

/-- Strong Laplacian `Δu = tr(D²u) ∈ L²(Ω)` for `u ∈ H²(Ω)`. -/
def laplacianWkp2 (u : TauCeti.Wkp volume Ω 2 2) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (TauCeti.Wkp.iteratedGradient 1 u x)

theorem laplacianWkp2_def (u : TauCeti.Wkp volume Ω 2 2) (x : EuclideanSpace ℝ (Fin d)) :
    laplacianWkp2 u x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (TauCeti.Wkp.iteratedGradient 1 u x) := by
  rfl

theorem memLp_laplacianWkp2 (u : TauCeti.Wkp volume Ω 2 2) :
    MemLp (laplacianWkp2 u) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let trCLM : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))).comp (ContinuousLinearMap.coeLM ℝ))
  have hcomp : MemLp (trCLM ∘ TauCeti.Wkp.iteratedGradient 1 u) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    trCLM.comp_memLp (TauCeti.Wkp.iteratedGradient 1 u)
  have heq : (trCLM ∘ TauCeti.Wkp.iteratedGradient 1 u) = laplacianWkp2 u := by
    ext x; rfl
  rwa [heq] at hcomp

/-- Cellwise diffusion integration by parts on `K` for `u ∈ BrokenH2 T` and `v ∈ BrokenH1 T`. -/
theorem setIntegral_cell_diffusion_ibp (T : PolyhedralMesh Ω Cell Face) (K : Cell)
    (u : BrokenH2 T) (v : BrokenH1 T) :
    ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (TauCeti.Wkp.iteratedGradient 1 (u K) x) * TauCeti.W1p.value (v K) x +
          ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T u) K x,
            TauCeti.W1p.gradient (v K) x⟫_ℝ) =
      ∑ i : ↥(T.mesh.cellFaces K),
        ∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ), T.cellNormal K i⟫_ℝ *
          ∫ x in T.cellFacetSet K i,
            (T.cellFacetTraceL K i (BrokenH2.partialW1p T u K j) x) *
              (T.cellFacetTraceL K i (v K) x)
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
  have hcell_j : ∀ j : Fin d,
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          (⟪EuclideanSpace.single j (1 : ℝ),
              TauCeti.W1p.gradient (BrokenH2.partialW1p T u K j) x⟫_ℝ * TauCeti.W1p.value (v K) x +
            TauCeti.W1p.value (BrokenH2.partialW1p T u K j) x *
              ⟪EuclideanSpace.single j (1 : ℝ), TauCeti.W1p.gradient (v K) x⟫_ℝ) =
        ∑ i : ↥(T.mesh.cellFaces K),
          ⟪EuclideanSpace.single j (1 : ℝ), T.cellNormal K i⟫_ℝ *
            ∫ x in T.cellFacetSet K i,
              (T.cellFacetTraceL K i (BrokenH2.partialW1p T u K j) x) *
                (T.cellFacetTraceL K i (v K) x)
                ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
    fun j ↦ setIntegral_cell_dirGrad_mul_value_add_mul_dirGrad T K
      (EuclideanSpace.single j (1 : ℝ)) (BrokenH2.partialW1p T u K j) (v K)
  have hint_j : ∀ j : Fin d, Integrable
      (fun x ↦ ⟪EuclideanSpace.single j (1 : ℝ),
          TauCeti.W1p.gradient (BrokenH2.partialW1p T u K j) x⟫_ℝ * TauCeti.W1p.value (v K) x +
        TauCeti.W1p.value (BrokenH2.partialW1p T u K j) x *
          ⟪EuclideanSpace.single j (1 : ℝ), TauCeti.W1p.gradient (v K) x⟫_ℝ)
      (volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) := fun j ↦ by
    have hi₁ : Integrable
        (fun x ↦ ⟪EuclideanSpace.single j (1 : ℝ),
          TauCeti.W1p.gradient (BrokenH2.partialW1p T u K j) x⟫_ℝ * TauCeti.W1p.value (v K) x)
        (volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) :=
      ((Lp.memLp (cellDirGradL T K (EuclideanSpace.single j (1 : ℝ))
        (BrokenH2.partialW1p T u K j))).integrable_mul (Lp.memLp (TauCeti.W1p.value (v K)))).congr
        ((cellDirGradL_ae T K _ _).mono fun x hx ↦ by
          change cellDirGradL T K _ _ x * TauCeti.W1p.value (v K) x = _; rw [hx])
    have hi₂ : Integrable
        (fun x ↦ TauCeti.W1p.value (BrokenH2.partialW1p T u K j) x *
          ⟪EuclideanSpace.single j (1 : ℝ), TauCeti.W1p.gradient (v K) x⟫_ℝ)
        (volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) :=
      ((Lp.memLp (TauCeti.W1p.value (BrokenH2.partialW1p T u K j))).integrable_mul
        (Lp.memLp (cellDirGradL T K (EuclideanSpace.single j (1 : ℝ)) (v K)))).congr
        ((cellDirGradL_ae T K _ _).mono fun x hx ↦ by
          change TauCeti.W1p.value (BrokenH2.partialW1p T u K j) x *
            cellDirGradL T K _ _ x = _; rw [hx])
    exact hi₁.add hi₂
  have hsum := congrArg (Finset.sum Finset.univ) (funext hcell_j)
  rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint_j j)] at hsum
  have hae_lhs :
      (fun x ↦ ∑ j : Fin d,
          (⟪EuclideanSpace.single j (1 : ℝ),
              TauCeti.W1p.gradient (BrokenH2.partialW1p T u K j) x⟫_ℝ * TauCeti.W1p.value (v K) x +
            TauCeti.W1p.value (BrokenH2.partialW1p T u K j) x *
              ⟪EuclideanSpace.single j (1 : ℝ), TauCeti.W1p.gradient (v K) x⟫_ℝ)) =ᵐ[
        volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (TauCeti.Wkp.iteratedGradient 1 (u K) x) * TauCeti.W1p.value (v K) x +
        ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T u) K x, TauCeti.W1p.gradient (v K) x⟫_ℝ := by
    filter_upwards [ae_all_iff.mpr (BrokenH2.gradient_partialW1p_ae T u K),
      ae_all_iff.mpr (BrokenH2.value_partialW1p_ae T u K)] with x hg hv
    have h1 : (∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ),
          TauCeti.W1p.gradient (BrokenH2.partialW1p T u K j) x⟫_ℝ * TauCeti.W1p.value (v K) x) =
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (TauCeti.Wkp.iteratedGradient 1 (u K) x) * TauCeti.W1p.value (v K) x := by
      rw [← Finset.sum_mul, ← sum_inner_single_adjoint_eq_trace]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hg j]
    have h2 : (∑ j : Fin d, TauCeti.W1p.value (BrokenH2.partialW1p T u K j) x *
          ⟪EuclideanSpace.single j (1 : ℝ), TauCeti.W1p.gradient (v K) x⟫_ℝ) =
        ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T u) K x, TauCeti.W1p.gradient (v K) x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hv j, EuclideanSpace.inner_single_left]
      simp [mul_comm]
    rw [Finset.sum_add_distrib, h1, h2]
  rw [integral_congr_ae hae_lhs, Finset.sum_comm] at hsum
  exact hsum

private def diffCellFlux (T : PolyhedralMesh Ω Cell Face) (uB : BrokenH2 T)
    (v : BrokenH10 T) (K : Cell) (i : ↥(T.mesh.cellFaces K)) : ℝ :=
  ∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ), T.cellNormal K i⟫_ℝ *
    ∫ x in T.cellFacetSet K i,
      (T.cellFacetTraceL K i (BrokenH2.partialW1p T uB K j) x) *
        (T.cellFacetTraceL K i (v.1 K) x)
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]

private lemma diffCellFlux_boundary_eq_zero (T : PolyhedralMesh Ω Cell Face) (uB : BrokenH2 T)
    (v : BrokenH10 T) (K : Cell) (e : Face) (he : e ∈ T.mesh.cellFaces K)
    (hbd : e ∈ T.boundaryFaces) : diffCellFlux T uB v K ⟨e, he⟩ = 0 := by
  have hv0 := ((hasZeroBoundaryTrace_def T v.1).mp ((mem_brokenH10Submodule_iff T).mp v.2))
    K e he hbd
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hint0 : ∫ x in T.cellFacetSet K ⟨e, he⟩,
      (T.cellFacetTraceL K ⟨e, he⟩ (BrokenH2.partialW1p T uB K j) x) *
        (T.cellFacetTraceL K ⟨e, he⟩ (v.1 K) x)
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] = 0 := by
    have hae0 : (fun x ↦ (T.cellFacetTraceL K ⟨e, he⟩ (BrokenH2.partialW1p T uB K j) x) *
        (T.cellFacetTraceL K ⟨e, he⟩ (v.1 K) x)) =ᵐ[
        (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
          Measure (EuclideanSpace ℝ (Fin d))).restrict (T.cellFacetSet K ⟨e, he⟩)]
        (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
        Measure (EuclideanSpace ℝ (Fin d))).restrict (T.cellFacetSet K ⟨e, he⟩))] with x hx
      have hvx : (T.cellFacetTraceL K ⟨e, he⟩ (v.1 K) x) =
          (0 : Lp ℝ 2 ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
            Measure (EuclideanSpace ℝ (Fin d))).restrict (T.cellFacetSet K ⟨e, he⟩))) x := by
        rw [hv0]
      rw [hvx, hx, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae hae0, integral_zero]
  rw [hint0, mul_zero]

private lemma diffCellFlux_left_eq (T : PolyhedralMesh Ω Cell Face)
    (u : TauCeti.Wkp volume Ω 2 2) (v : BrokenH10 T) (e : ↥T.mesh.interiorFaces) :
    diffCellFlux T (BrokenH2.ofWkp T u) v (T.faceLeft e) (T.leftIdx e) =
      ∫ x in T.interiorFacetSet e,
        traceLeft T v.1 e x * ⟪T.faceUnitNormal e, avgGrad T (BrokenH2.ofWkp T u) e x⟫_ℝ
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
  let uB := BrokenH2.ofWkp T u
  have _ := T.isFiniteMeasure_facetMeasure e
  have hL_int : ∀ j : Fin d, Integrable
      (fun x ↦ ⟪EuclideanSpace.single j (1 : ℝ), T.faceUnitNormal e⟫_ℝ *
        (T.cellFacetTraceL (T.faceLeft e) (T.leftIdx e)
          (BrokenH2.partialW1p T uB (T.faceLeft e) j) x *
        T.cellFacetTraceL (T.faceLeft e) (T.leftIdx e) (v.1 (T.faceLeft e)) x))
      (T.facetMeasure e) := fun j ↦
    ((Lp.memLp (T.cellFacetTraceL (T.faceLeft e) (T.leftIdx e)
      (BrokenH2.partialW1p T uB (T.faceLeft e) j))).integrable_mul
      (Lp.memLp (T.cellFacetTraceL (T.faceLeft e) (T.leftIdx e)
        (v.1 (T.faceLeft e))))).const_mul _
  have hpull : diffCellFlux T uB v (T.faceLeft e) (T.leftIdx e) =
      ∑ j : Fin d, ∫ x in T.interiorFacetSet e,
        ⟪EuclideanSpace.single j (1 : ℝ), T.faceUnitNormal e⟫_ℝ *
          (T.cellFacetTraceL (T.faceLeft e) (T.leftIdx e)
            (BrokenH2.partialW1p T uB (T.faceLeft e) j) x *
          T.cellFacetTraceL (T.faceLeft e) (T.leftIdx e) (v.1 (T.faceLeft e)) x)
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
    dsimp only [diffCellFlux]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_const_mul, PolyhedralMesh.faceUnitNormal_def]
  rw [hpull, ← integral_finsetSum Finset.univ (fun j _ ↦ hL_int j)]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr (gradTraceLeft_coord_ae T uB e)] with x hx
  have heq_avg : gradTraceLeft T uB e = avgGrad T uB e :=
    (avgGrad_ofWkp_eq_gradTraceLeft T u e).symm
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  rw [← traceLeft_def, ← heq_avg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hx j, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
  ring

private lemma integral_right_facet_eq (T : PolyhedralMesh Ω Cell Face)
    (e : ↥T.mesh.interiorFaces) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in T.cellFacetSet (T.faceRight e) (T.rightIdx e), f x
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      ∫ x in T.interiorFacetSet e, f x
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
  congrArg (fun μ ↦ ∫ x, f x ∂μ) (T.facetMeasure_right_eq e)

private lemma diffCellFlux_right_integrable (T : PolyhedralMesh Ω Cell Face)
    (u : TauCeti.Wkp volume Ω 2 2) (v : BrokenH10 T) (e : ↥T.mesh.interiorFaces) (j : Fin d) :
    Integrable
      (fun x ↦ ⟪EuclideanSpace.single j (1 : ℝ), -T.faceUnitNormal e⟫_ℝ *
        (T.cellFacetTraceL (T.faceRight e) (T.rightIdx e)
          (BrokenH2.partialW1p T (BrokenH2.ofWkp T u) (T.faceRight e) j) x *
        T.cellFacetTraceL (T.faceRight e) (T.rightIdx e) (v.1 (T.faceRight e)) x))
      (T.facetMeasure e) := by
  let uB := BrokenH2.ofWkp T u
  have hm := ((Lp.memLp (T.cellFacetTraceL (T.faceRight e) (T.rightIdx e)
    (BrokenH2.partialW1p T uB (T.faceRight e) j))).integrable_mul
    (Lp.memLp (T.cellFacetTraceL (T.faceRight e) (T.rightIdx e)
      (v.1 (T.faceRight e))))).const_mul
    ⟪EuclideanSpace.single j (1 : ℝ), -T.faceUnitNormal e⟫_ℝ
  exact (T.facetMeasure_right_eq e) ▸ hm

private lemma diffCellFlux_right_pull (T : PolyhedralMesh Ω Cell Face)
    (u : TauCeti.Wkp volume Ω 2 2) (v : BrokenH10 T) (e : ↥T.mesh.interiorFaces) :
    diffCellFlux T (BrokenH2.ofWkp T u) v (T.faceRight e) (T.rightIdx e) =
      ∑ j : Fin d, ∫ x in T.interiorFacetSet e,
        ⟪EuclideanSpace.single j (1 : ℝ), -T.faceUnitNormal e⟫_ℝ *
          (T.cellFacetTraceL (T.faceRight e) (T.rightIdx e)
            (BrokenH2.partialW1p T (BrokenH2.ofWkp T u) (T.faceRight e) j) x *
          T.cellFacetTraceL (T.faceRight e) (T.rightIdx e) (v.1 (T.faceRight e)) x)
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
  dsimp only [diffCellFlux]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_right_facet_eq T e _, T.cellNormal_right_eq_neg_left e,
    PolyhedralMesh.faceUnitNormal_def, ← integral_const_mul]

private lemma sum_inner_neg_single_mul_eq (n : EuclideanSpace ℝ (Fin d))
    (a : Fin d → ℝ) (g : EuclideanSpace ℝ (Fin d)) (c : ℝ) (ha : ∀ j : Fin d, g j = a j) :
    (∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ), -n⟫_ℝ * (a j * c)) =
      -(c * ⟪n, g⟫_ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ha j, inner_neg_right, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  ring

private lemma diffCellFlux_right_ae (T : PolyhedralMesh Ω Cell Face)
    (u : TauCeti.Wkp volume Ω 2 2) (v : BrokenH10 T) (e : ↥T.mesh.interiorFaces) :
    (fun x ↦ ∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ), -T.faceUnitNormal e⟫_ℝ *
        (T.cellFacetTraceL (T.faceRight e) (T.rightIdx e)
          (BrokenH2.partialW1p T (BrokenH2.ofWkp T u) (T.faceRight e) j) x *
        T.cellFacetTraceL (T.faceRight e) (T.rightIdx e) (v.1 (T.faceRight e)) x)) =ᵐ[
      T.facetMeasure e]
      fun x ↦ -(traceRight T v.1 e x *
        ⟪T.faceUnitNormal e, avgGrad T (BrokenH2.ofWkp T u) e x⟫_ℝ) := by
  have heq_avg : avgGrad T (BrokenH2.ofWkp T u) e = gradTraceRight T (BrokenH2.ofWkp T u) e :=
    (avgGrad_ofWkp_eq_gradTraceLeft T u e).trans (gradTraceLeft_ofWkp_eq_gradTraceRight T u e)
  filter_upwards [ae_all_iff.mpr (gradTraceRight_coord_ae T (BrokenH2.ofWkp T u) e),
    traceRight_ae_eq_polyhedronFacetTrace T v.1 e] with x hx htr
  rw [heq_avg, htr]
  exact sum_inner_neg_single_mul_eq (T.faceUnitNormal e) _ _ _ hx

private lemma diffCellFlux_right_eq (T : PolyhedralMesh Ω Cell Face)
    (u : TauCeti.Wkp volume Ω 2 2) (v : BrokenH10 T) (e : ↥T.mesh.interiorFaces) :
    diffCellFlux T (BrokenH2.ofWkp T u) v (T.faceRight e) (T.rightIdx e) =
      - ∫ x in T.interiorFacetSet e,
          traceRight T v.1 e x * ⟪T.faceUnitNormal e, avgGrad T (BrokenH2.ofWkp T u) e x⟫_ℝ
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
  have _ := T.isFiniteMeasure_facetMeasure e
  rw [diffCellFlux_right_pull T u v e,
    ← integral_finsetSum Finset.univ (fun j _ ↦ diffCellFlux_right_integrable T u v e j),
    ← integral_neg]
  exact integral_congr_ae (diffCellFlux_right_ae T u v e)

private lemma diffCellFlux_pair_eq (T : PolyhedralMesh Ω Cell Face)
    (u : TauCeti.Wkp volume Ω 2 2) (v : BrokenH10 T) (e : ↥T.mesh.interiorFaces) :
    diffCellFlux T (BrokenH2.ofWkp T u) v (T.faceLeft e) (T.leftIdx e) +
        diffCellFlux T (BrokenH2.ofWkp T u) v (T.faceRight e) (T.rightIdx e) =
      ∫ x in T.interiorFacetSet e,
        ⟪jumpVec T v.1 e x, avgGrad T (BrokenH2.ofWkp T u) e x⟫_ℝ
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
  let uB := BrokenH2.ofWkp T u
  have _ := T.isFiniteMeasure_facetMeasure e
  have hiL : Integrable
      (fun x ↦ traceLeft T v.1 e x * ⟪T.faceUnitNormal e, avgGrad T uB e x⟫_ℝ)
      (T.facetMeasure e) :=
    ((Lp.memLp (traceLeft T v.1 e)).integrable_mul
      (Lp.memLp ((innerSL ℝ (T.faceUnitNormal e)).compLpL 2 (T.facetMeasure e)
        (avgGrad T uB e)))).congr (by
      filter_upwards [(innerSL ℝ (T.faceUnitNormal e)).coeFn_compLpL (p := 2)
        (avgGrad T uB e)] with x hx
      change traceLeft T v.1 e x * _ = _
      rw [hx, innerSL_apply_apply])
  have hiR : Integrable
      (fun x ↦ traceRight T v.1 e x * ⟪T.faceUnitNormal e, avgGrad T uB e x⟫_ℝ)
      (T.facetMeasure e) :=
    ((Lp.memLp (traceRight T v.1 e)).integrable_mul
      (Lp.memLp ((innerSL ℝ (T.faceUnitNormal e)).compLpL 2 (T.facetMeasure e)
        (avgGrad T uB e)))).congr (by
      filter_upwards [(innerSL ℝ (T.faceUnitNormal e)).coeFn_compLpL (p := 2)
        (avgGrad T uB e)] with x hx
      change traceRight T v.1 e x * _ = _
      rw [hx, innerSL_apply_apply])
  rw [diffCellFlux_left_eq T u v e, diffCellFlux_right_eq T u v e, ← sub_eq_add_neg,
    ← integral_sub hiL hiR]
  refine integral_congr_ae ?_
  filter_upwards [uJump_ae_eq T v.1 e, inner_jumpVec_avgGrad_ae T v.1 uB e] with x hj hja
  rw [← sub_mul, ← hj, ← hja]

/-- Broken SIP diffusion consistency for global `u ∈ H²(Ω)` and `v ∈ BrokenH10 T`:
`∑_K ∫_K ∇u · ∇v - ∑_e ∫_e ⟦v⟧ · {{∇u}} = - ∫_Ω (Δu) v`. -/
theorem setIntegral_broken_diffusion_h2_eq (T : PolyhedralMesh Ω Cell Face)
    (u : TauCeti.Wkp volume Ω 2 2) (v : BrokenH10 T) :
    (∑ K ∈ (@Finset.univ Cell T.fintypeCell),
        ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T (BrokenH2.ofWkp T u)) K x,
            BrokenH1.grad T v.1 K x⟫_ℝ) -
      ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e,
          ⟪jumpVec T v.1 e x, avgGrad T (BrokenH2.ofWkp T u) e x⟫_ℝ
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
      - ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        laplacianWkp2 u x * BrokenH1.globalL2 T v.1 x := by
  let _ := T.fintypeCell
  let uB := BrokenH2.ofWkp T u
  have hcell_sum :
      (∑ K : Cell, ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          (laplacianWkp2 u x * BrokenH1.globalL2 T v.1 x +
            ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T uB) K x, BrokenH1.grad T v.1 K x⟫_ℝ)) =
        ∑ e : ↥T.mesh.interiorFaces,
          ∫ x in T.interiorFacetSet e,
            ⟪jumpVec T v.1 e x, avgGrad T uB e x⟫_ℝ
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
    calc (∑ K : Cell, ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            (laplacianWkp2 u x * BrokenH1.globalL2 T v.1 x +
              ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T uB) K x, BrokenH1.grad T v.1 K x⟫_ℝ))
        = ∑ K : Cell, ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
                (TauCeti.Wkp.iteratedGradient 1 (uB K) x) * TauCeti.W1p.value (v.1 K) x +
              ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T uB) K x,
                TauCeti.W1p.gradient (v.1 K) x⟫_ℝ) := by
            refine Finset.sum_congr rfl fun K _ ↦ integral_congr_ae ?_
            filter_upwards [TauCeti.Wkp.iteratedGradient_restrictL_ae (T.cellDomain_subset K) 1 u,
              BrokenH1.globalL2_ae_eq_cell T v.1 K] with x hxg hxv
            dsimp only [uB]
            rw [laplacianWkp2_def, ← hxg, ← BrokenH2.ofWkp_def T u K, hxv,
              BrokenH1.grad_def T v.1 K]
      _ = ∑ K : Cell, ∑ i : ↥(T.mesh.cellFaces K), diffCellFlux T uB v K i :=
            Finset.sum_congr rfl fun K _ ↦ setIntegral_cell_diffusion_ibp T K uB v.1
      _ = ∑ e : ↥T.mesh.interiorFaces,
            (diffCellFlux T uB v (T.faceLeft e) (T.leftIdx e) +
              diffCellFlux T uB v (T.faceRight e) (T.rightIdx e)) :=
            sum_cells_facets_eq_interior T (diffCellFlux T uB v)
              (diffCellFlux_boundary_eq_zero T uB v)
      _ = ∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
            ⟪jumpVec T v.1 e x, avgGrad T uB e x⟫_ℝ
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
            Finset.sum_congr rfl fun e _ ↦ diffCellFlux_pair_eq T u v e
  have hcell_split : ∀ K : Cell,
      ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          (laplacianWkp2 u x * BrokenH1.globalL2 T v.1 x +
            ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T uB) K x, BrokenH1.grad T v.1 K x⟫_ℝ) =
        (∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            laplacianWkp2 u x * BrokenH1.globalL2 T v.1 x) +
          ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T uB) K x, BrokenH1.grad T v.1 K x⟫_ℝ := by
    intro K
    have hi1 : Integrable (fun x ↦ laplacianWkp2 u x * BrokenH1.globalL2 T v.1 x)
        (volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) :=
      (MeasureTheory.MemLp.mono_measure
          (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)) le_rfl)
          (memLp_laplacianWkp2 u)).integrable_mul
        (MeasureTheory.MemLp.mono_measure
          (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)) le_rfl)
          (Lp.memLp (BrokenH1.globalL2 T v.1)))
    have hi2 : Integrable
        (fun x ↦ ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T uB) K x, BrokenH1.grad T v.1 K x⟫_ℝ)
        (volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) :=
      MeasureTheory.MemLp.integrable_inner
        (Lp.memLp (BrokenH1.grad T (BrokenH2.toBrokenH1 T uB) K))
        (Lp.memLp (BrokenH1.grad T v.1 K))
    exact integral_add hi1 hi2
  simp_rw [hcell_split, Finset.sum_add_distrib] at hcell_sum
  have hdom : ∑ K : Cell, ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        laplacianWkp2 u x * BrokenH1.globalL2 T v.1 x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        laplacianWkp2 u x * BrokenH1.globalL2 T v.1 x :=
    (T.setIntegral_domain_eq_sum_cells
      ((memLp_laplacianWkp2 u).integrable_mul (Lp.memLp (BrokenH1.globalL2 T v.1)))).symm
  rw [hdom] at hcell_sum
  linarith

end BrokenDiffusionIBP

end Papers.arxiv_2410_05040

end

