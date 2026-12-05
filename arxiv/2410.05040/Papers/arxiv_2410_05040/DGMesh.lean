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

public import Papers.arxiv_2410_05040.Domain
public import PaperLib.NumericalAnalysis.HybridHighOrder.Mesh
public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Polyhedral Meshes, Broken Sobolev Spaces, and Interior-Facet Operators

Formalizes the discontinuous Galerkin mesh and broken Sobolev framework of Barrenechea, Pryer, and
Trenam (`arXiv:2410.05040`): conforming `PolyhedralMesh` (with nonempty bounded open convex
polyhedral cells and local facet mesh size `facetMeshSize`), domain integral splitting, partial
weak-derivative operators `wkpPartialW1pL`, broken Sobolev spaces `BrokenH1`/`BrokenH2`/`BrokenH10`
and `HasZeroBoundaryTrace`, and interior-facet trace, jump, and average operators (`traceLeft`,
`traceRight`, `uJump`, `avg`, `jumpVec`, `gradTraceLeft`, `gradTraceRight`, `avgGrad`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_05040

/-! ### 1. Conforming Polyhedral Meshes and Domain Integral Splitting -/

section MeshDefinition

/-- Conforming polyhedral mesh on an open domain `Ω ⊂ ℝ^d` (`1 ≤ d`), pairing
`HybridHighOrder.PolytopalMesh` with nonempty bounded open convex polyhedral cells and consistent
interior facet orientation. -/
structure PolyhedralMesh {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Cell Face : Type*) where
  /-- Underlying abstract polytopal mesh connectivity. -/
  mesh : HybridHighOrder.PolytopalMesh Cell Face
  /-- Finiteness instance for the cell index type. -/
  [fintypeCell : Fintype Cell]
  /-- Decidable equality for the cell index type. -/
  [decidableEqCell : DecidableEq Cell]
  /-- Finiteness instance for the face index type. -/
  [fintypeFace : Fintype Face]
  /-- Decidable equality for the face index type. -/
  [decidableEqFace : DecidableEq Face]
  hd : 1 ≤ d
  conforming : mesh.IsConformingPartition
  /-- Outward unit normal vector on each face of each cell. -/
  cellNormal : (K : Cell) → ↥(mesh.cellFaces K) → EuclideanSpace ℝ (Fin d)
  /-- Half-space offset threshold defining each cell's half-space inequalities. -/
  cellThreshold : (K : Cell) → ↥(mesh.cellFaces K) → ℝ
  cellNormal_norm : ∀ K i, ‖cellNormal K i‖ = 1
  cellNormal_pairwise : ∀ K, Pairwise fun i j ↦ cellNormal K i ≠ cellNormal K j
  cellDomain_subset : ∀ K, TauCeti.openPolyhedronOpens (cellNormal K) (cellThreshold K) ≤ Ω
  cellDomain_bdd : ∀ K,
    Bornology.IsBounded (TauCeti.openPolyhedron (cellNormal K) (cellThreshold K))
  cellDomain_nonempty : ∀ K,
    (TauCeti.openPolyhedron (cellNormal K) (cellThreshold K)).Nonempty
  cellDomain_disjoint : Pairwise fun K₁ K₂ ↦
    Disjoint (TauCeti.openPolyhedron (cellNormal K₁) (cellThreshold K₁))
      (TauCeti.openPolyhedron (cellNormal K₂) (cellThreshold K₂))
  volume_sdiff_cells_eq_zero :
    volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \
      ⋃ K : Cell, TauCeti.openPolyhedron (cellNormal K) (cellThreshold K)) = 0
  /-- Left incident cell sharing an interior face. -/
  faceLeft : ↥mesh.interiorFaces → Cell
  /-- Right incident cell sharing an interior face. -/
  faceRight : ↥mesh.interiorFaces → Cell
  faceLeft_ne_faceRight : ∀ e, faceLeft e ≠ faceRight e
  faceLeft_mem_cellFaces : ∀ e, e.1 ∈ mesh.cellFaces (faceLeft e)
  faceRight_mem_cellFaces : ∀ e, e.1 ∈ mesh.cellFaces (faceRight e)
  cellNormal_right_eq_neg_left : ∀ e,
    cellNormal (faceRight e) ⟨e.1, faceRight_mem_cellFaces e⟩ =
      -cellNormal (faceLeft e) ⟨e.1, faceLeft_mem_cellFaces e⟩
  polyhedronFacet_right_eq_left : ∀ e,
    TauCeti.polyhedronFacet (cellNormal (faceRight e)) (cellThreshold (faceRight e))
        ⟨e.1, faceRight_mem_cellFaces e⟩ =
      TauCeti.polyhedronFacet (cellNormal (faceLeft e)) (cellThreshold (faceLeft e))
        ⟨e.1, faceLeft_mem_cellFaces e⟩
  interiorFacet_sdiff_domain_null : ∀ e,
    (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
        Measure (EuclideanSpace ℝ (Fin d))).restrict
      (TauCeti.polyhedronFacet (cellNormal (faceLeft e)) (cellThreshold (faceLeft e))
        ⟨e.1, faceLeft_mem_cellFaces e⟩) (Ω : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0
  boundaryFacet_disjoint_domain : ∀ K e (he : e ∈ mesh.cellFaces K),
    e ∈ mesh.boundaryFaces →
      Disjoint (TauCeti.polyhedronFacet (cellNormal K) (cellThreshold K) ⟨e, he⟩)
        (Ω : Set (EuclideanSpace ℝ (Fin d)))

namespace PolyhedralMesh

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}

/-- Open polyhedral domain of cell `K`. -/
abbrev cellDomain (T : PolyhedralMesh Ω Cell Face) (K : Cell) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.openPolyhedronOpens (T.cellNormal K) (T.cellThreshold K)

theorem coe_cellDomain_nonempty (T : PolyhedralMesh Ω Cell Face) (K : Cell) :
    (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  T.cellDomain_nonempty K

theorem interior_cellDomain_nonempty (T : PolyhedralMesh Ω Cell Face) (K : Cell) :
    (interior (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))).Nonempty := by
  rw [(T.cellDomain K).isOpen.interior_eq]; exact T.cellDomain_nonempty K

theorem interior_closure_cellDomain_nonempty (T : PolyhedralMesh Ω Cell Face) (K : Cell) :
    (interior (closure (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))))).Nonempty :=
  (T.interior_cellDomain_nonempty K).mono (interior_mono subset_closure)

/-- Geometric facet set of the `i`-th face of cell `K`. -/
abbrev cellFacetSet (T : PolyhedralMesh Ω Cell Face) (K : Cell)
    (i : ↥(T.mesh.cellFaces K)) : Set (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.polyhedronFacet (T.cellNormal K) (T.cellThreshold K) i

/-- Index of interior facet `e` in `T.faceLeft e`. -/
abbrev leftIdx (T : PolyhedralMesh Ω Cell Face) (e : ↥T.mesh.interiorFaces) :
    ↥(T.mesh.cellFaces (T.faceLeft e)) := ⟨e.1, T.faceLeft_mem_cellFaces e⟩

/-- Index of interior facet `e` in `T.faceRight e`. -/
abbrev rightIdx (T : PolyhedralMesh Ω Cell Face) (e : ↥T.mesh.interiorFaces) :
    ↥(T.mesh.cellFaces (T.faceRight e)) := ⟨e.1, T.faceRight_mem_cellFaces e⟩

/-- Geometric set of interior facet `e`. -/
abbrev interiorFacetSet (T : PolyhedralMesh Ω Cell Face) (e : ↥T.mesh.interiorFaces) :
    Set (EuclideanSpace ℝ (Fin d)) := T.cellFacetSet (T.faceLeft e) (T.leftIdx e)

/-- `(d - 1)`-dimensional Euclidean Hausdorff measure restricted to interior facet `e`. -/
abbrev facetMeasure (T : PolyhedralMesh Ω Cell Face) (e : ↥T.mesh.interiorFaces) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
    Measure (EuclideanSpace ℝ (Fin d))).restrict (T.interiorFacetSet e)

/-- Local facet mesh size `h_e = min(h_{K₁}, h_{K₂})` on interior facet `e`. -/
def facetMeshSize (T : PolyhedralMesh Ω Cell Face) (e : ↥T.mesh.interiorFaces) : ℝ :=
  min (T.mesh.cellDiam (T.faceLeft e)) (T.mesh.cellDiam (T.faceRight e))

theorem facetMeshSize_def (T : PolyhedralMesh Ω Cell Face) (e : ↥T.mesh.interiorFaces) :
    T.facetMeshSize e =
      min (T.mesh.cellDiam (T.faceLeft e)) (T.mesh.cellDiam (T.faceRight e)) := by rfl

theorem facetMeshSize_pos (T : PolyhedralMesh Ω Cell Face) (e : ↥T.mesh.interiorFaces) :
    0 < T.facetMeshSize e :=
  lt_min (T.mesh.cellDiam_pos (T.faceLeft e)) (T.mesh.cellDiam_pos (T.faceRight e))

theorem facetMeshSize_le_left (T : PolyhedralMesh Ω Cell Face) (e : ↥T.mesh.interiorFaces) :
    T.facetMeshSize e ≤ T.mesh.cellDiam (T.faceLeft e) := min_le_left _ _

theorem facetMeshSize_le_right (T : PolyhedralMesh Ω Cell Face) (e : ↥T.mesh.interiorFaces) :
    T.facetMeshSize e ≤ T.mesh.cellDiam (T.faceRight e) := min_le_right _ _

/-- Facet trace operator `W^{1,2}(K) →L[ℝ] L²(Γ_{K,i})` for face `i` of cell `K`. -/
def cellFacetTraceL (T : PolyhedralMesh Ω Cell Face) (K : Cell)
    (i : ↥(T.mesh.cellFaces K)) :
    TauCeti.W1p volume (T.cellDomain K) 2 →L[ℝ]
      Lp ℝ 2 ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
        Measure (EuclideanSpace ℝ (Fin d))).restrict (T.cellFacetSet K i)) :=
  let _ : Nonempty (Fin d) := ⟨⟨0, T.hd⟩⟩
  TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top (T.cellDomain_bdd K) i

theorem cellFacetTraceL_def (T : PolyhedralMesh Ω Cell Face) (K : Cell)
    (i : ↥(T.mesh.cellFaces K)) :
    T.cellFacetTraceL K i =
      (let _ : Nonempty (Fin d) := ⟨⟨0, T.hd⟩⟩
       TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top (T.cellDomain_bdd K) i) := by
  rfl

theorem cellFacetTraceL_ae_eq_of_continuousOn (T : PolyhedralMesh Ω Cell Face) (K : Cell)
    (i : ↥(T.mesh.cellFaces K)) {w : TauCeti.W1p volume (T.cellDomain K) 2}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))))
    (hw : TauCeti.W1p.value w =ᵐ[volume.restrict
      (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))] f) :
    (T.cellFacetTraceL K i w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
        Measure (EuclideanSpace ℝ (Fin d))).restrict (T.cellFacetSet K i)] f :=
  have _ : Nonempty (Fin d) := ⟨⟨0, T.hd⟩⟩
  TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top
    (T.cellDomain_bdd K) i hf hw

/-- Boundary faces of `T`. -/
def boundaryFaces (T : PolyhedralMesh Ω Cell Face) : Finset Face :=
  let _ := T.fintypeFace; let _ := T.decidableEqFace; T.mesh.boundaryFaces
theorem boundaryFaces_def (T : PolyhedralMesh Ω Cell Face) : T.boundaryFaces =
    (let _ := T.fintypeFace; let _ := T.decidableEqFace; T.mesh.boundaryFaces) := by rfl
@[simp] theorem mem_boundaryFaces_iff (T : PolyhedralMesh Ω Cell Face) {F : Face} :
    F ∈ T.boundaryFaces ↔ ¬ T.mesh.isInteriorFace F := by
  let _ := T.fintypeFace; let _ := T.decidableEqFace; exact T.mesh.mem_boundaryFaces_iff

/-- Cells adjacent to face `F`. -/
def faceCells (T : PolyhedralMesh Ω Cell Face) (F : Face) : Finset Cell :=
  let _ := T.fintypeCell; let _ := T.decidableEqFace; T.mesh.faceCells F
theorem faceCells_def (T : PolyhedralMesh Ω Cell Face) (F : Face) : T.faceCells F =
    (let _ := T.fintypeCell; let _ := T.decidableEqFace; T.mesh.faceCells F) := by rfl
@[simp] theorem mem_faceCells_iff (T : PolyhedralMesh Ω Cell Face) {F : Face} {K : Cell} :
    K ∈ T.faceCells F ↔ F ∈ T.mesh.cellFaces K := by
  let _ := T.fintypeCell; let _ := T.decidableEqFace; exact T.mesh.mem_faceCells_iff

/-- Canonical unit normal `n_e = n_{K₁}` pointing from `faceLeft e` into `faceRight e`. -/
def faceUnitNormal (T : PolyhedralMesh Ω Cell Face) (e : ↥T.mesh.interiorFaces) :
    EuclideanSpace ℝ (Fin d) := T.cellNormal (T.faceLeft e) (T.leftIdx e)
theorem faceUnitNormal_def (T : PolyhedralMesh Ω Cell Face) (e : ↥T.mesh.interiorFaces) :
    T.faceUnitNormal e = T.cellNormal (T.faceLeft e) (T.leftIdx e) := by rfl
@[simp] theorem norm_faceUnitNormal (T : PolyhedralMesh Ω Cell Face)
    (e : ↥T.mesh.interiorFaces) : ‖T.faceUnitNormal e‖ = 1 :=
  T.cellNormal_norm (T.faceLeft e) (T.leftIdx e)

theorem facetMeasure_right_eq (T : PolyhedralMesh Ω Cell Face) (e : ↥T.mesh.interiorFaces) :
    (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
        Measure (EuclideanSpace ℝ (Fin d))).restrict
      (T.cellFacetSet (T.faceRight e) (T.rightIdx e)) = T.facetMeasure e :=
  congrArg _ (T.polyhedronFacet_right_eq_left e)

theorem isFiniteMeasure_cellDomain (T : PolyhedralMesh Ω Cell Face) (K : Cell) :
    IsFiniteMeasure (volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) :=
  isFiniteMeasure_restrict_of_isBounded (T.cellDomain_bdd K)

private lemma domain_ae_eq_iUnion_cells (T : PolyhedralMesh Ω Cell Face) :
    (Ω : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
      ⋃ K : Cell, (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))) :=
  MeasureTheory.ae_eq_set.mpr
    ⟨by simpa only [TauCeti.coe_openPolyhedronOpens] using T.volume_sdiff_cells_eq_zero, by
      rw [Set.sdiff_eq_empty.mpr (Set.iUnion_subset fun K ↦
        SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)), measure_empty]⟩

theorem isFiniteMeasure_domain (T : PolyhedralMesh Ω Cell Face) :
    IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let _ := T.fintypeCell; refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, measure_congr T.domain_ae_eq_iUnion_cells]
  refine lt_of_le_of_lt (measure_iUnion_le _) ?_; rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun K _ ↦ by
    have _ := T.isFiniteMeasure_cellDomain K
    simpa only [Measure.restrict_apply_univ] using measure_lt_top
      (volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) univ

theorem isFiniteMeasure_facetMeasure (T : PolyhedralMesh Ω Cell Face)
    (e : ↥T.mesh.interiorFaces) : IsFiniteMeasure (T.facetMeasure e) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top
        (T.cellNormal_norm (T.faceLeft e)) (T.cellThreshold (T.faceLeft e))
        (T.cellDomain_bdd (T.faceLeft e)) (T.leftIdx e)⟩

theorem faceCells_interior_eq_pair (T : PolyhedralMesh Ω Cell Face)
    (e : ↥T.mesh.interiorFaces) :
    T.faceCells e.1 = (let _ := T.decidableEqCell; {T.faceLeft e, T.faceRight e}) := by
  let _ := T.decidableEqCell
  have hsub : ({T.faceLeft e, T.faceRight e} : Finset Cell) ⊆ T.faceCells e.1 := fun K hK ↦ by
    rw [T.mem_faceCells_iff]; rcases Finset.mem_insert.mp hK with rfl | hK
    · exact T.faceLeft_mem_cellFaces e
    · rw [Finset.mem_singleton.mp hK]; exact T.faceRight_mem_cellFaces e
  exact (Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_pair (T.faceLeft_ne_faceRight e)]; exact (T.conforming.1 e.1 e.2).le)).symm

/-- Cellwise integrability on `T` is equivalent to integrability on `Ω`. -/
theorem integrableOn_domain_iff (T : PolyhedralMesh Ω Cell Face)
    {E : Type*} [NormedAddCommGroup E] {f : EuclideanSpace ℝ (Fin d) → E} :
    IntegrableOn f (Ω : Set (EuclideanSpace ℝ (Fin d))) ↔
      ∀ K : Cell, IntegrableOn f (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))) := by
  let _ := T.fintypeCell
  rw [integrableOn_congr_set_ae T.domain_ae_eq_iUnion_cells]; exact integrableOn_finite_iUnion

/-- Domain integral splitting `∫_Ω f = ∑_{K ∈ 𝒯} ∫_K f` for integrable `f`. -/
theorem setIntegral_domain_eq_sum_cells (T : PolyhedralMesh Ω Cell Face)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : IntegrableOn f (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x =
      ∑ K ∈ (@Finset.univ Cell T.fintypeCell),
        ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))), f x := by
  let _ := T.fintypeCell
  rw [setIntegral_congr_set T.domain_ae_eq_iUnion_cells]
  exact integral_iUnion_fintype (fun K ↦ (T.cellDomain K).isOpen.measurableSet)
    T.cellDomain_disjoint (T.integrableOn_domain_iff.mp hf)

end PolyhedralMesh

end MeshDefinition

/-! ### 2. Broken Sobolev Spaces `BrokenH1`, `BrokenH2`, and `BrokenH10` -/

section PartialW1pHelpers

variable {d : ℕ}

private def adjApplyCLM (v : EuclideanSpace ℝ (Fin d)) :
    TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) 1 →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ↦
        ContinuousLinearMap.adjoint A v
      map_add' := fun _ _ ↦ by change ContinuousLinearMap.adjoint (_ + _) v = _; simp
      map_smul' := fun _ _ ↦ by change ContinuousLinearMap.adjoint (_ • _) v = _; simp }

private lemma partialW1p_weakFDeriv {U : Opens (EuclideanSpace ℝ (Fin d))}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : TauCeti.Wkp volume U q 2) (j : Fin d) :
    TauCeti.HasWeakFDerivOn volume U
      ((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).compLpL q
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)))
      (fun x ↦ innerSL ℝ ((adjApplyCLM (EuclideanSpace.single j (1 : ℝ))).compLpL q
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
        (TauCeti.Wkp.iteratedGradient 1 w) x)) := by
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  have hH := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient (mu := volume) (Omega := U) (p := q) 0 w
  rw [← TauCeti.Wkp.gradient_firstOrder_one] at hH
  refine ((hH.clm_comp (innerSL ℝ ej)).congr_ae
    ((innerSL ℝ ej).coeFn_compLpL _).symm).congr_ae_deriv ?_
  filter_upwards [(adjApplyCLM ej).coeFn_compLpL (TauCeti.Wkp.iteratedGradient 1 w)] with x hx
  ext h; rw [hx, innerSL_apply_apply, adjApplyCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]

private def wkpPartialW1p {U : Opens (EuclideanSpace ℝ (Fin d))} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : TauCeti.Wkp volume U q 2) (j : Fin d) : TauCeti.W1p volume U q :=
  TauCeti.W1p.mk
    ((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).compLpL q
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)))
    ((adjApplyCLM (EuclideanSpace.single j (1 : ℝ))).compLpL q
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
      (TauCeti.Wkp.iteratedGradient 1 w)) (partialW1p_weakFDeriv w j)

private lemma value_wkpPartialW1p {U : Opens (EuclideanSpace ℝ (Fin d))} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (w : TauCeti.Wkp volume U q 2) (j : Fin d) :
    TauCeti.W1p.value (wkpPartialW1p w j) =
      (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).compLpL q
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)) :=
  TauCeti.W1p.value_mk _ _ _

private lemma gradient_wkpPartialW1p {U : Opens (EuclideanSpace ℝ (Fin d))} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (w : TauCeti.Wkp volume U q 2) (j : Fin d) :
    TauCeti.W1p.gradient (wkpPartialW1p w j) =
      (adjApplyCLM (EuclideanSpace.single j (1 : ℝ))).compLpL q
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
        (TauCeti.Wkp.iteratedGradient 1 w) :=
  TauCeti.W1p.gradient_mk _ _ _

private lemma wkpPartialW1p_add {U : Opens (EuclideanSpace ℝ (Fin d))} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w₁ w₂ : TauCeti.Wkp volume U q 2) (j : Fin d) :
    wkpPartialW1p (w₁ + w₂) j = wkpPartialW1p w₁ j + wkpPartialW1p w₂ j := by
  have hfo : TauCeti.Wkp.firstOrder 1 (w₁ + w₂) =
      TauCeti.Wkp.firstOrder 1 w₁ + TauCeti.Wkp.firstOrder 1 w₂ := by
    rw [← TauCeti.Wkp.firstOrderL_apply, map_add, TauCeti.Wkp.firstOrderL_apply,
      TauCeti.Wkp.firstOrderL_apply]
  have hig : TauCeti.Wkp.iteratedGradient 1 (w₁ + w₂) =
      TauCeti.Wkp.iteratedGradient 1 w₁ + TauCeti.Wkp.iteratedGradient 1 w₂ := by
    rw [← TauCeti.Wkp.iteratedGradientL_apply, map_add, TauCeti.Wkp.iteratedGradientL_apply,
      TauCeti.Wkp.iteratedGradientL_apply]
  apply TauCeti.W1p.ext
  · rw [value_wkpPartialW1p, hfo, TauCeti.W1p.gradient_add, map_add]
    conv_rhs =>
      rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply, value_wkpPartialW1p, value_wkpPartialW1p]
  · rw [TauCeti.W1p.gradient_add, gradient_wkpPartialW1p, gradient_wkpPartialW1p,
      gradient_wkpPartialW1p, hig, map_add]

private lemma wkpPartialW1p_smul {U : Opens (EuclideanSpace ℝ (Fin d))} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (c : ℝ) (w : TauCeti.Wkp volume U q 2) (j : Fin d) :
    wkpPartialW1p (c • w) j = c • wkpPartialW1p w j := by
  let Vj : TauCeti.Wkp volume U q 2 →L[ℝ]
      Lp ℝ q (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).compLpL q
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))).comp
      ((TauCeti.W1p.gradientL (mu := volume) (Omega := U) (p := q)).comp
        (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := U) (p := q) 1))
  let Gj : TauCeti.Wkp volume U q 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) q (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((adjApplyCLM (EuclideanSpace.single j (1 : ℝ))).compLpL q
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))).comp
      (TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := U) (p := q) 1)
  apply TauCeti.W1p.ext
  · have hlhs : TauCeti.W1p.value (wkpPartialW1p (c • w) j) = Vj (c • w) := by
      rw [value_wkpPartialW1p, ← TauCeti.Wkp.firstOrderL_apply, ← TauCeti.W1p.gradientL_apply]
      rfl
    have hrhs : TauCeti.W1p.value (wkpPartialW1p w j) = Vj w := by
      rw [value_wkpPartialW1p, ← TauCeti.Wkp.firstOrderL_apply, ← TauCeti.W1p.gradientL_apply]
      rfl
    rw [hlhs, Vj.map_smul c w, ← TauCeti.W1p.valueL_apply,
      (TauCeti.W1p.valueL (mu := volume) (Omega := U) (p := q)).map_smul,
      TauCeti.W1p.valueL_apply, hrhs]
  · have hlhs : TauCeti.W1p.gradient (wkpPartialW1p (c • w) j) = Gj (c • w) := by
      rw [gradient_wkpPartialW1p, ← TauCeti.Wkp.iteratedGradientL_apply]
      rfl
    have hrhs : TauCeti.W1p.gradient (wkpPartialW1p w j) = Gj w := by
      rw [gradient_wkpPartialW1p, ← TauCeti.Wkp.iteratedGradientL_apply]
      rfl
    rw [hlhs, Gj.map_smul c w, ← TauCeti.W1p.gradientL_apply,
      (TauCeti.W1p.gradientL (mu := volume) (Omega := U) (p := q)).map_smul,
      TauCeti.W1p.gradientL_apply, hrhs]

private lemma norm_wkpPartialW1p_le {U : Opens (EuclideanSpace ℝ (Fin d))} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (w : TauCeti.Wkp volume U q 2) (j : Fin d) :
    ‖wkpPartialW1p w j‖ ≤
      (‖(innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).compLpL q
          (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))‖ *
        ‖TauCeti.W1p.gradientL (mu := volume) (Omega := U) (p := q)‖ *
        ‖TauCeti.Wkp.firstOrderL (mu := volume) (Omega := U) (p := q) 1‖ +
       ‖(adjApplyCLM (EuclideanSpace.single j (1 : ℝ))).compLpL q
          (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))‖ *
        ‖TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := U) (p := q) 1‖) * ‖w‖ := by
  let L₁ := (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).compLpL q
    (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
  let L₂ := TauCeti.W1p.gradientL (mu := volume) (Omega := U) (p := q)
  let L₃ := TauCeti.Wkp.firstOrderL (mu := volume) (Omega := U) (p := q) 1
  let M₁ := (adjApplyCLM (EuclideanSpace.single j (1 : ℝ))).compLpL q
    (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
  let M₂ := TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := U) (p := q) 1
  have hle : ‖wkpPartialW1p w j‖ ≤ ‖L₁ (L₂ (L₃ w))‖ + ‖M₁ (M₂ w)‖ := by
    have h0 := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (wkpPartialW1p w j)
    rw [value_wkpPartialW1p, gradient_wkpPartialW1p, ← TauCeti.Wkp.firstOrderL_apply,
      ← TauCeti.W1p.gradientL_apply, ← TauCeti.Wkp.iteratedGradientL_apply] at h0
    exact h0
  have h1 : ‖L₁ (L₂ (L₃ w))‖ ≤ ‖L₁‖ * ‖L₂‖ * ‖L₃‖ * ‖w‖ := by
    calc ‖L₁ (L₂ (L₃ w))‖
        ≤ ‖L₁‖ * ‖L₂ (L₃ w)‖ := ContinuousLinearMap.le_opNorm L₁ _
      _ ≤ ‖L₁‖ * (‖L₂‖ * ‖L₃ w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm L₂ _) (norm_nonneg L₁)
      _ ≤ ‖L₁‖ * (‖L₂‖ * (‖L₃‖ * ‖w‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm L₃ w) (norm_nonneg L₂))
            (norm_nonneg L₁)
      _ = ‖L₁‖ * ‖L₂‖ * ‖L₃‖ * ‖w‖ := by ring
  have h2 : ‖M₁ (M₂ w)‖ ≤ ‖M₁‖ * ‖M₂‖ * ‖w‖ := by
    calc ‖M₁ (M₂ w)‖
        ≤ ‖M₁‖ * ‖M₂ w‖ := ContinuousLinearMap.le_opNorm M₁ _
      _ ≤ ‖M₁‖ * (‖M₂‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm M₂ w) (norm_nonneg M₁)
      _ = ‖M₁‖ * ‖M₂‖ * ‖w‖ := by ring
  exact hle.trans (by rw [add_mul]; exact add_le_add h1 h2)

/-- The `j`-th partial derivative `(∇w)_j` as a CLM `W^{2,q}(U) →L[ℝ] W^{1,q}(U)`. -/
def wkpPartialW1pL {U : Opens (EuclideanSpace ℝ (Fin d))} {q : ℝ≥0∞} [Fact (1 ≤ q)] (j : Fin d) :
    TauCeti.Wkp volume U q 2 →L[ℝ] TauCeti.W1p volume U q :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ wkpPartialW1p w j
      map_add' := fun w₁ w₂ ↦ wkpPartialW1p_add w₁ w₂ j
      map_smul' := fun c w ↦ wkpPartialW1p_smul c w j }
    (‖(innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).compLpL q
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))‖ *
      ‖TauCeti.W1p.gradientL (mu := volume) (Omega := U) (p := q)‖ *
      ‖TauCeti.Wkp.firstOrderL (mu := volume) (Omega := U) (p := q) 1‖ +
     ‖(adjApplyCLM (EuclideanSpace.single j (1 : ℝ))).compLpL q
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))‖ *
      ‖TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := U) (p := q) 1‖)
    (fun w ↦ norm_wkpPartialW1p_le w j)

private lemma wkpPartialW1pL_apply {U : Opens (EuclideanSpace ℝ (Fin d))}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : TauCeti.Wkp volume U q 2) (j : Fin d) :
    wkpPartialW1pL j w = wkpPartialW1p w j := rfl

theorem value_wkpPartialW1pL_ae {U : Opens (EuclideanSpace ℝ (Fin d))}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : TauCeti.Wkp volume U q 2) (j : Fin d) :
    TauCeti.W1p.value (wkpPartialW1pL j w) =ᵐ[volume.restrict
      (U : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) x) j := by
  rw [wkpPartialW1pL_apply, value_wkpPartialW1p]
  filter_upwards [(innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).coeFn_compLpL (p := q)
    (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w))] with x hx
  rw [hx, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  simp only [starRingEnd_apply, star_one, one_mul]

theorem gradient_wkpPartialW1pL_ae {U : Opens (EuclideanSpace ℝ (Fin d))}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : TauCeti.Wkp volume U q 2) (j : Fin d) :
    TauCeti.W1p.gradient (wkpPartialW1pL j w) =ᵐ[volume.restrict
      (U : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ContinuousLinearMap.adjoint (TauCeti.Wkp.iteratedGradient 1 w x)
        (EuclideanSpace.single j (1 : ℝ)) := by
  rw [wkpPartialW1pL_apply, gradient_wkpPartialW1p]
  filter_upwards [(adjApplyCLM (EuclideanSpace.single j (1 : ℝ))).coeFn_compLpL (p := q)
    (TauCeti.Wkp.iteratedGradient 1 w)] with x hx
  rw [hx, adjApplyCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

end PartialW1pHelpers

section BrokenSpaces

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}

/-- Broken `H¹(𝒯)` Sobolev space `∏_{K ∈ 𝒯} W^{1,2}(K)`. -/
abbrev BrokenH1 (T : PolyhedralMesh Ω Cell Face) : Type _ :=
  (K : Cell) → TauCeti.W1p volume (T.cellDomain K) 2

/-- Broken `H²(𝒯)` Sobolev space `∏_{K ∈ 𝒯} W^{2,2}(K)`. -/
abbrev BrokenH2 (T : PolyhedralMesh Ω Cell Face) : Type _ :=
  (K : Cell) → TauCeti.Wkp volume (T.cellDomain K) 2 2

variable (T : PolyhedralMesh Ω Cell Face)

/-- Cellwise `L²(K)` value component of `w ∈ BrokenH1 T`. -/
def BrokenH1.value (w : BrokenH1 T) (K : Cell) :
    Lp ℝ 2 (volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) :=
  TauCeti.W1p.value (w K)
theorem BrokenH1.value_def (w : BrokenH1 T) (K : Cell) :
    BrokenH1.value T w K = TauCeti.W1p.value (w K) := by rfl
@[simp] theorem BrokenH1.value_add (w₁ w₂ : BrokenH1 T) (K : Cell) :
    BrokenH1.value T (w₁ + w₂) K = BrokenH1.value T w₁ K + BrokenH1.value T w₂ K := by
  simp only [BrokenH1.value, Pi.add_apply, ← TauCeti.W1p.valueL_apply, map_add]
@[simp] theorem BrokenH1.value_sub (w₁ w₂ : BrokenH1 T) (K : Cell) :
    BrokenH1.value T (w₁ - w₂) K = BrokenH1.value T w₁ K - BrokenH1.value T w₂ K := by
  simp only [BrokenH1.value, Pi.sub_apply, ← TauCeti.W1p.valueL_apply, map_sub]
@[simp] theorem BrokenH1.value_smul (c : ℝ) (w : BrokenH1 T) (K : Cell) :
    BrokenH1.value T (c • w) K = c • BrokenH1.value T w K := by
  simp only [BrokenH1.value, Pi.smul_apply, ← TauCeti.W1p.valueL_apply, map_smul]
@[simp] theorem BrokenH1.value_zero (K : Cell) : BrokenH1.value T 0 K = 0 := by
  simp only [BrokenH1.value, Pi.zero_apply, ← TauCeti.W1p.valueL_apply, map_zero]

/-- Cellwise weak gradient `∇w|_K ∈ L²(K; ℝ^d)` of `w ∈ BrokenH1 T`. -/
def BrokenH1.grad (w : BrokenH1 T) (K : Cell) :
    Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))) :=
  TauCeti.W1p.gradient (w K)
theorem BrokenH1.grad_def (w : BrokenH1 T) (K : Cell) :
    BrokenH1.grad T w K = TauCeti.W1p.gradient (w K) := by rfl
@[simp] theorem BrokenH1.grad_add (w₁ w₂ : BrokenH1 T) (K : Cell) :
    BrokenH1.grad T (w₁ + w₂) K = BrokenH1.grad T w₁ K + BrokenH1.grad T w₂ K := by
  simp only [BrokenH1.grad, Pi.add_apply, ← TauCeti.W1p.gradientL_apply, map_add]
@[simp] theorem BrokenH1.grad_sub (w₁ w₂ : BrokenH1 T) (K : Cell) :
    BrokenH1.grad T (w₁ - w₂) K = BrokenH1.grad T w₁ K - BrokenH1.grad T w₂ K := by
  simp only [BrokenH1.grad, Pi.sub_apply, ← TauCeti.W1p.gradientL_apply, map_sub]
@[simp] theorem BrokenH1.grad_smul (c : ℝ) (w : BrokenH1 T) (K : Cell) :
    BrokenH1.grad T (c • w) K = c • BrokenH1.grad T w K := by
  simp only [BrokenH1.grad, Pi.smul_apply, ← TauCeti.W1p.gradientL_apply, map_smul]
@[simp] theorem BrokenH1.grad_zero (K : Cell) : BrokenH1.grad T 0 K = 0 := by
  simp only [BrokenH1.grad, Pi.zero_apply, ← TauCeti.W1p.gradientL_apply, map_zero]

/-- Squared broken `L²(Ω)` norm `∑_{K ∈ 𝒯} ‖w|_K‖²_{L²(K)}`. -/
def brokenL2NormSq (w : BrokenH1 T) : ℝ :=
  ∑ K ∈ (@Finset.univ Cell T.fintypeCell), ‖TauCeti.W1p.value (w K)‖ ^ 2
theorem brokenL2NormSq_def (w : BrokenH1 T) : brokenL2NormSq T w =
    ∑ K ∈ (@Finset.univ Cell T.fintypeCell), ‖TauCeti.W1p.value (w K)‖ ^ 2 := by rfl

/-- Squared broken `H¹(𝒯)` gradient seminorm `∑_{K ∈ 𝒯} ‖∇(w|_K)‖²_{L²(K)}`. -/
def brokenH1GradNormSq (w : BrokenH1 T) : ℝ :=
  ∑ K ∈ (@Finset.univ Cell T.fintypeCell), ‖TauCeti.W1p.gradient (w K)‖ ^ 2
theorem brokenH1GradNormSq_def (w : BrokenH1 T) : brokenH1GradNormSq T w =
    ∑ K ∈ (@Finset.univ Cell T.fintypeCell), ‖TauCeti.W1p.gradient (w K)‖ ^ 2 := by rfl

/-- Glued global `L²(Ω)` function obtained by zero-extending each cell value `w|_K` to `Ω`. -/
def BrokenH1.globalL2 (w : BrokenH1 T) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  let _ := T.fintypeCell
  ∑ K : Cell,
    TauCeti.extendByZeroLpₗᵢ ℝ volume (T.cellDomain K).isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)) (TauCeti.W1p.value (w K))
theorem BrokenH1.globalL2_def (w : BrokenH1 T) :
    BrokenH1.globalL2 T w =
      (let _ := T.fintypeCell
       ∑ K : Cell,
         TauCeti.extendByZeroLpₗᵢ ℝ volume (T.cellDomain K).isOpen.measurableSet.nullMeasurableSet
           (SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)) (TauCeti.W1p.value (w K))) := by
  rfl
@[simp] theorem BrokenH1.globalL2_add (w₁ w₂ : BrokenH1 T) :
    BrokenH1.globalL2 T (w₁ + w₂) = BrokenH1.globalL2 T w₁ + BrokenH1.globalL2 T w₂ := by
  let _ := T.fintypeCell
  simp only [BrokenH1.globalL2, Pi.add_apply, ← TauCeti.W1p.valueL_apply, map_add,
    Finset.sum_add_distrib]
@[simp] theorem BrokenH1.globalL2_sub (w₁ w₂ : BrokenH1 T) :
    BrokenH1.globalL2 T (w₁ - w₂) = BrokenH1.globalL2 T w₁ - BrokenH1.globalL2 T w₂ := by
  let _ := T.fintypeCell
  simp only [BrokenH1.globalL2, Pi.sub_apply, ← TauCeti.W1p.valueL_apply, map_sub,
    Finset.sum_sub_distrib]
@[simp] theorem BrokenH1.globalL2_smul (c : ℝ) (w : BrokenH1 T) :
    BrokenH1.globalL2 T (c • w) = c • BrokenH1.globalL2 T w := by
  let _ := T.fintypeCell
  simp only [BrokenH1.globalL2, Pi.smul_apply, ← TauCeti.W1p.valueL_apply, map_smul,
    Finset.smul_sum]
@[simp] theorem BrokenH1.globalL2_zero : BrokenH1.globalL2 T 0 = 0 := by
  let _ := T.fintypeCell
  simp only [BrokenH1.globalL2, Pi.zero_apply, ← TauCeti.W1p.valueL_apply, map_zero,
    Finset.sum_const_zero]

theorem BrokenH1.globalL2_ae_eq_cell (w : BrokenH1 T) (K : Cell) :
    (BrokenH1.globalL2 T w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
      TauCeti.W1p.value (w K) := by
  let _ := T.fintypeCell; let _ := T.decidableEqCell
  have hsub : ∀ J : Cell, (T.cellDomain J : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set _) :=
    fun J ↦ SetLike.coe_subset_coe.mpr (T.cellDomain_subset J)
  have hother : ∀ J : Cell, J ≠ K → ∀ᵐ x ∂volume.restrict (T.cellDomain K : Set _),
      TauCeti.extendByZeroLpₗᵢ ℝ volume (T.cellDomain J).isOpen.measurableSet.nullMeasurableSet
        (hsub J) (TauCeti.W1p.value (w J)) x = 0 := fun J hJK ↦ by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub K)
        (TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ (μ := volume)
          (T.cellDomain J).isOpen.measurableSet.nullMeasurableSet (hsub J)
          (TauCeti.W1p.value (w J))),
      ae_restrict_mem (T.cellDomain K).isOpen.measurableSet] with x hx hxK
    exact hx (disjoint_left.mp (T.cellDomain_disjoint hJK.symm) hxK)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub K)
      (Lp.coeFn_fun_finsetSum Finset.univ fun J : Cell ↦
        TauCeti.extendByZeroLpₗᵢ ℝ volume (T.cellDomain J).isOpen.measurableSet.nullMeasurableSet
          (hsub J) (TauCeti.W1p.value (w J))),
    TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ (μ := volume)
      (T.cellDomain K).isOpen.measurableSet.nullMeasurableSet (hsub K)
      (TauCeti.W1p.value (w K)),
    ae_all_iff.mpr fun J ↦ eventually_imp_distrib_left.mpr
      fun (hJK : J ≠ K) ↦ hother J hJK] with x hxs hxk hxo
  rw [BrokenH1.globalL2, hxs,
    Finset.sum_eq_single K (fun J _ hJK ↦ hxo J hJK) (fun h ↦ absurd (Finset.mem_univ K) h), hxk]

theorem norm_globalL2_sq (w : BrokenH1 T) :
    ‖BrokenH1.globalL2 T w‖ ^ 2 = brokenL2NormSq T w := by
  let _ := T.fintypeCell; rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hint : IntegrableOn (fun x ↦ ⟪BrokenH1.globalL2 T w x, BrokenH1.globalL2 T w x⟫_ℝ)
      (Ω : Set _) :=
    (Lp.memLp (BrokenH1.globalL2 T w)).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  rw [T.setIntegral_domain_eq_sum_cells hint, brokenL2NormSq_def]
  refine Finset.sum_congr rfl fun K _ ↦ ?_; rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae ((BrokenH1.globalL2_ae_eq_cell T w K).mono fun _ h ↦ by
    dsimp only; rw [h])

/-- Forget the second-order weak Hessian on each cell, viewing `BrokenH2 T` in `BrokenH1 T`. -/
def BrokenH2.toBrokenH1 (w : BrokenH2 T) : BrokenH1 T := fun K ↦ TauCeti.Wkp.lowerOrder 1 (w K)
theorem BrokenH2.toBrokenH1_def (w : BrokenH2 T) (K : Cell) :
    BrokenH2.toBrokenH1 T w K = TauCeti.Wkp.lowerOrder 1 (w K) := by rfl
@[simp] theorem BrokenH2.toBrokenH1_add (w₁ w₂ : BrokenH2 T) :
    BrokenH2.toBrokenH1 T (w₁ + w₂) = BrokenH2.toBrokenH1 T w₁ + BrokenH2.toBrokenH1 T w₂ := by
  funext K
  simp only [BrokenH2.toBrokenH1, Pi.add_apply, ← TauCeti.Wkp.lowerOrderL_apply, map_add]; rfl
@[simp] theorem BrokenH2.toBrokenH1_sub (w₁ w₂ : BrokenH2 T) :
    BrokenH2.toBrokenH1 T (w₁ - w₂) = BrokenH2.toBrokenH1 T w₁ - BrokenH2.toBrokenH1 T w₂ := by
  funext K
  simp only [BrokenH2.toBrokenH1, Pi.sub_apply, ← TauCeti.Wkp.lowerOrderL_apply, map_sub]; rfl
@[simp] theorem BrokenH2.toBrokenH1_smul (c : ℝ) (w : BrokenH2 T) :
    BrokenH2.toBrokenH1 T (c • w) = c • BrokenH2.toBrokenH1 T w := by
  funext K
  simp only [BrokenH2.toBrokenH1, Pi.smul_apply, ← TauCeti.Wkp.lowerOrderL_apply, map_smul]; rfl
@[simp] theorem BrokenH2.toBrokenH1_zero : BrokenH2.toBrokenH1 T 0 = 0 := by
  funext K
  simp only [BrokenH2.toBrokenH1, Pi.zero_apply, ← TauCeti.Wkp.lowerOrderL_apply, map_zero]; rfl

/-- The `j`-th partial derivative `(∇(w|_K))_j` as a CLM `BrokenH2 T →L[ℝ] W^{1,2}(K)`. -/
def BrokenH2.partialW1pL (K : Cell) (j : Fin d) :
    BrokenH2 T →L[ℝ] TauCeti.W1p volume (T.cellDomain K) 2 :=
  (wkpPartialW1pL j).comp (ContinuousLinearMap.proj K)

/-- The `j`-th partial derivative `(∇(w|_K))_j ∈ W^{1,2}(K)` of `w ∈ BrokenH2 T`. -/
def BrokenH2.partialW1p (w : BrokenH2 T) (K : Cell) (j : Fin d) :
    TauCeti.W1p volume (T.cellDomain K) 2 := BrokenH2.partialW1pL T K j w
theorem BrokenH2.partialW1p_def (w : BrokenH2 T) (K : Cell) (j : Fin d) :
    BrokenH2.partialW1p T w K j = wkpPartialW1pL j (w K) := by rfl
theorem BrokenH2.partialW1pL_apply (w : BrokenH2 T) (K : Cell) (j : Fin d) :
    BrokenH2.partialW1pL T K j w = BrokenH2.partialW1p T w K j := by rfl
@[simp] theorem BrokenH2.partialW1p_add (w₁ w₂ : BrokenH2 T) (K : Cell) (j : Fin d) :
    BrokenH2.partialW1p T (w₁ + w₂) K j =
      BrokenH2.partialW1p T w₁ K j + BrokenH2.partialW1p T w₂ K j :=
  LinearMap.map_add (BrokenH2.partialW1pL T K j).toLinearMap w₁ w₂
@[simp] theorem BrokenH2.partialW1p_sub (w₁ w₂ : BrokenH2 T) (K : Cell) (j : Fin d) :
    BrokenH2.partialW1p T (w₁ - w₂) K j =
      BrokenH2.partialW1p T w₁ K j - BrokenH2.partialW1p T w₂ K j :=
  LinearMap.map_sub (BrokenH2.partialW1pL T K j).toLinearMap w₁ w₂
@[simp] theorem BrokenH2.partialW1p_smul (c : ℝ) (w : BrokenH2 T) (K : Cell) (j : Fin d) :
    BrokenH2.partialW1p T (c • w) K j = c • BrokenH2.partialW1p T w K j :=
  LinearMap.map_smul (BrokenH2.partialW1pL T K j).toLinearMap c w
@[simp] theorem BrokenH2.partialW1p_zero (K : Cell) (j : Fin d) :
    BrokenH2.partialW1p T 0 K j = 0 := LinearMap.map_zero (BrokenH2.partialW1pL T K j).toLinearMap

theorem BrokenH2.value_partialW1p_ae (w : BrokenH2 T) (K : Cell) (j : Fin d) :
    TauCeti.W1p.value (BrokenH2.partialW1p T w K j) =ᵐ[
      volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ (BrokenH1.grad T (BrokenH2.toBrokenH1 T w) K x) j := by
  filter_upwards [value_wkpPartialW1pL_ae (w K) j] with x hx
  exact hx.trans (congrArg (fun z : TauCeti.W1p volume (T.cellDomain K) 2 ↦
    (TauCeti.W1p.gradient z x) j) (TauCeti.Wkp.firstOrder_one (w K)))

theorem BrokenH2.gradient_partialW1p_ae (w : BrokenH2 T) (K : Cell) (j : Fin d) :
    TauCeti.W1p.gradient (BrokenH2.partialW1p T w K j) =ᵐ[
      volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ContinuousLinearMap.adjoint (TauCeti.Wkp.iteratedGradient 1 (w K) x)
        (EuclideanSpace.single j (1 : ℝ)) :=
  gradient_wkpPartialW1pL_ae (w K) j

/-- Predicate that a broken `H¹(𝒯)` function has zero trace on every boundary facet. -/
def HasZeroBoundaryTrace (w : BrokenH1 T) : Prop :=
  ∀ (K : Cell) (e : Face) (he : e ∈ T.mesh.cellFaces K), e ∈ T.boundaryFaces →
    T.cellFacetTraceL K ⟨e, he⟩ (w K) = 0
theorem hasZeroBoundaryTrace_def (w : BrokenH1 T) : HasZeroBoundaryTrace T w =
    (∀ (K : Cell) (e : Face) (he : e ∈ T.mesh.cellFaces K), e ∈ T.boundaryFaces →
      T.cellFacetTraceL K ⟨e, he⟩ (w K) = 0) := by rfl
@[simp] theorem hasZeroBoundaryTrace_zero : HasZeroBoundaryTrace T 0 := fun _ _ _ _ ↦ by
  simp only [Pi.zero_apply, map_zero]
theorem hasZeroBoundaryTrace_add {w₁ w₂ : BrokenH1 T}
    (h₁ : HasZeroBoundaryTrace T w₁) (h₂ : HasZeroBoundaryTrace T w₂) :
    HasZeroBoundaryTrace T (w₁ + w₂) := fun K e he hbd ↦ by
  simp only [Pi.add_apply, map_add, h₁ K e he hbd, h₂ K e he hbd, add_zero]
theorem hasZeroBoundaryTrace_smul (c : ℝ) {w : BrokenH1 T} (hw : HasZeroBoundaryTrace T w) :
    HasZeroBoundaryTrace T (c • w) := fun K e he hbd ↦ by
  simp only [Pi.smul_apply, map_smul, hw K e he hbd, smul_zero]
theorem hasZeroBoundaryTrace_sub {w₁ w₂ : BrokenH1 T}
    (h₁ : HasZeroBoundaryTrace T w₁) (h₂ : HasZeroBoundaryTrace T w₂) :
    HasZeroBoundaryTrace T (w₁ - w₂) := fun K e he hbd ↦ by
  simp only [Pi.sub_apply, map_sub, h₁ K e he hbd, h₂ K e he hbd, sub_zero]

theorem isClosed_hasZeroBoundaryTrace : IsClosed {w : BrokenH1 T | HasZeroBoundaryTrace T w} := by
  have heq : {w : BrokenH1 T | HasZeroBoundaryTrace T w} =
      ⋂ (p : Σ K : Cell, {e : ↥(T.mesh.cellFaces K) // e.1 ∈ T.boundaryFaces}),
        {w : BrokenH1 T | T.cellFacetTraceL p.1 p.2.1 (w p.1) = 0} := by
    ext w; simp only [mem_ofPred_eq, HasZeroBoundaryTrace, mem_iInter, Sigma.forall, Subtype.forall]
  rw [heq]; exact isClosed_iInter fun p ↦ isClosed_eq
    ((T.cellFacetTraceL p.1 p.2.1).continuous.comp (continuous_apply p.1)) continuous_const

/-- Submodule of broken `H¹(𝒯)` functions with vanishing boundary facet traces. -/
def brokenH10Submodule : Submodule ℝ (BrokenH1 T) where
  carrier := {w | HasZeroBoundaryTrace T w}
  zero_mem' := hasZeroBoundaryTrace_zero T
  add_mem' ha hb := hasZeroBoundaryTrace_add T ha hb
  smul_mem' c _ h := hasZeroBoundaryTrace_smul T c h
@[simp] theorem mem_brokenH10Submodule_iff {w : BrokenH1 T} :
    w ∈ brokenH10Submodule T ↔ HasZeroBoundaryTrace T w := by rfl

/-- Broken `H¹` space with strongly enforced zero Dirichlet boundary traces. -/
abbrev BrokenH10 : Type _ := ↥(brokenH10Submodule T)

end BrokenSpaces

/-! ### 3. Facet Traces, Jump Operators, and Average Operators -/

section FacetOperators

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}
variable (T : PolyhedralMesh Ω Cell Face)

/-- Left-cell trace operator `w ↦ w|_{K₁}|_e` on interior facet `e` as a CLM. -/
def traceLeftL (e : ↥T.mesh.interiorFaces) : BrokenH1 T →L[ℝ] Lp ℝ 2 (T.facetMeasure e) :=
  (T.cellFacetTraceL (T.faceLeft e) (T.leftIdx e)).comp (ContinuousLinearMap.proj (T.faceLeft e))

/-- Left-cell trace `w|_{K₁}|_e` of `w ∈ BrokenH1 T` on interior facet `e`. -/
def traceLeft (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) : Lp ℝ 2 (T.facetMeasure e) :=
  traceLeftL T e w
theorem traceLeft_def (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    traceLeft T w e = T.cellFacetTraceL (T.faceLeft e) (T.leftIdx e) (w (T.faceLeft e)) := by rfl
@[simp] theorem traceLeftL_apply (e : ↥T.mesh.interiorFaces) (w : BrokenH1 T) :
    traceLeftL T e w = traceLeft T w e := by rfl
@[simp] theorem traceLeft_add (w₁ w₂ : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    traceLeft T (w₁ + w₂) e = traceLeft T w₁ e + traceLeft T w₂ e :=
  LinearMap.map_add (traceLeftL T e).toLinearMap w₁ w₂
@[simp] theorem traceLeft_smul (c : ℝ) (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    traceLeft T (c • w) e = c • traceLeft T w e :=
  LinearMap.map_smul (traceLeftL T e).toLinearMap c w
@[simp] theorem traceLeft_sub (w₁ w₂ : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    traceLeft T (w₁ - w₂) e = traceLeft T w₁ e - traceLeft T w₂ e :=
  LinearMap.map_sub (traceLeftL T e).toLinearMap w₁ w₂
@[simp] theorem traceLeft_zero (e : ↥T.mesh.interiorFaces) : traceLeft T 0 e = 0 :=
  LinearMap.map_zero (traceLeftL T e).toLinearMap

/-- Right-cell trace operator `w ↦ w|_{K₂}|_e` on interior facet `e` as a CLM. -/
def traceRightL (e : ↥T.mesh.interiorFaces) : BrokenH1 T →L[ℝ] Lp ℝ 2 (T.facetMeasure e) :=
  (Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
    (by rw [one_smul, T.facetMeasure_right_eq e])).comp
    ((T.cellFacetTraceL (T.faceRight e) (T.rightIdx e)).comp
      (ContinuousLinearMap.proj (T.faceRight e)))

/-- Right-cell trace `w|_{K₂}|_e` of `w ∈ BrokenH1 T` on interior facet `e`. -/
def traceRight (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) : Lp ℝ 2 (T.facetMeasure e) :=
  traceRightL T e w
@[simp] theorem traceRightL_apply (e : ↥T.mesh.interiorFaces) (w : BrokenH1 T) :
    traceRightL T e w = traceRight T w e := by rfl
@[simp] theorem traceRight_add (w₁ w₂ : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    traceRight T (w₁ + w₂) e = traceRight T w₁ e + traceRight T w₂ e :=
  LinearMap.map_add (traceRightL T e).toLinearMap w₁ w₂
@[simp] theorem traceRight_smul (c : ℝ) (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    traceRight T (c • w) e = c • traceRight T w e :=
  LinearMap.map_smul (traceRightL T e).toLinearMap c w
@[simp] theorem traceRight_sub (w₁ w₂ : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    traceRight T (w₁ - w₂) e = traceRight T w₁ e - traceRight T w₂ e :=
  LinearMap.map_sub (traceRightL T e).toLinearMap w₁ w₂
@[simp] theorem traceRight_zero (e : ↥T.mesh.interiorFaces) : traceRight T 0 e = 0 :=
  LinearMap.map_zero (traceRightL T e).toLinearMap

theorem traceRight_ae_eq_polyhedronFacetTrace (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    (traceRight T w e : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[T.facetMeasure e]
      T.cellFacetTraceL (T.faceRight e) (T.rightIdx e) (w (T.faceRight e)) :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top _ _

theorem traceLeft_ae_eq_of_continuousOn (w : BrokenH1 T)
    (e : ↥T.mesh.interiorFaces) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure (T.cellDomain (T.faceLeft e) : Set _)))
    (hw : TauCeti.W1p.value (w (T.faceLeft e)) =ᵐ[volume.restrict
      (T.cellDomain (T.faceLeft e) : Set _)] f) :
    (traceLeft T w e : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[T.facetMeasure e] f :=
  T.cellFacetTraceL_ae_eq_of_continuousOn (T.faceLeft e) (T.leftIdx e) hf hw

theorem traceRight_ae_eq_of_continuousOn (w : BrokenH1 T)
    (e : ↥T.mesh.interiorFaces) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure (T.cellDomain (T.faceRight e) : Set _)))
    (hw : TauCeti.W1p.value (w (T.faceRight e)) =ᵐ[volume.restrict
      (T.cellDomain (T.faceRight e) : Set _)] f) :
    (traceRight T w e : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[T.facetMeasure e] f := by
  have htr := T.cellFacetTraceL_ae_eq_of_continuousOn (T.faceRight e) (T.rightIdx e) hf hw
  have htr' : ((T.cellFacetTraceL (T.faceRight e) (T.rightIdx e) (w (T.faceRight e)) :
      Lp ℝ 2 _) : _ → ℝ) =ᵐ[T.facetMeasure e] f := by
    change Filter.Eventually _ (ae (T.facetMeasure e)); rwa [← T.facetMeasure_right_eq e]
  exact (traceRight_ae_eq_polyhedronFacetTrace T w e).trans htr'

/-- Scalar jump operator `⌊w⌋_e = w|_{K₁} - w|_{K₂}` as a CLM on `BrokenH1 T`. -/
def uJumpL (e : ↥T.mesh.interiorFaces) : BrokenH1 T →L[ℝ] Lp ℝ 2 (T.facetMeasure e) :=
  traceLeftL T e - traceRightL T e

/-- Scalar jump `⌊w⌋_e = w|_{K₁} - w|_{K₂}` of `w ∈ BrokenH1 T` across interior facet `e`. -/
def uJump (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) : Lp ℝ 2 (T.facetMeasure e) :=
  uJumpL T e w
theorem uJump_def (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    uJump T w e = traceLeft T w e - traceRight T w e := by rfl
@[simp] theorem uJumpL_apply (e : ↥T.mesh.interiorFaces) (w : BrokenH1 T) :
    uJumpL T e w = uJump T w e := by rfl
@[simp] theorem uJump_add (w₁ w₂ : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    uJump T (w₁ + w₂) e = uJump T w₁ e + uJump T w₂ e :=
  LinearMap.map_add (uJumpL T e).toLinearMap w₁ w₂
@[simp] theorem uJump_smul (c : ℝ) (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    uJump T (c • w) e = c • uJump T w e := LinearMap.map_smul (uJumpL T e).toLinearMap c w
@[simp] theorem uJump_sub (w₁ w₂ : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    uJump T (w₁ - w₂) e = uJump T w₁ e - uJump T w₂ e :=
  LinearMap.map_sub (uJumpL T e).toLinearMap w₁ w₂
@[simp] theorem uJump_zero (e : ↥T.mesh.interiorFaces) : uJump T 0 e = 0 :=
  LinearMap.map_zero (uJumpL T e).toLinearMap
theorem uJump_ae_eq (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    ∀ᵐ x ∂T.facetMeasure e, uJump T w e x = traceLeft T w e x - traceRight T w e x :=
  Lp.coeFn_sub (traceLeft T w e) (traceRight T w e)

/-- Average operator `{{w}}_e = (1 / 2)(w|_{K₁} + w|_{K₂})` as a CLM on `BrokenH1 T`. -/
def avgL (e : ↥T.mesh.interiorFaces) : BrokenH1 T →L[ℝ] Lp ℝ 2 (T.facetMeasure e) :=
  (1 / 2 : ℝ) • (traceLeftL T e + traceRightL T e)

/-- Facet average `{{w}}_e = (1 / 2)(w|_{K₁} + w|_{K₂})` of `w ∈ BrokenH1 T` on facet `e`. -/
def avg (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) : Lp ℝ 2 (T.facetMeasure e) := avgL T e w
theorem avg_def (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    avg T w e = (1 / 2 : ℝ) • (traceLeft T w e + traceRight T w e) := by rfl
@[simp] theorem avgL_apply (e : ↥T.mesh.interiorFaces) (w : BrokenH1 T) :
    avgL T e w = avg T w e := by rfl
@[simp] theorem avg_add (w₁ w₂ : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    avg T (w₁ + w₂) e = avg T w₁ e + avg T w₂ e := LinearMap.map_add (avgL T e).toLinearMap w₁ w₂
@[simp] theorem avg_smul (c : ℝ) (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    avg T (c • w) e = c • avg T w e := LinearMap.map_smul (avgL T e).toLinearMap c w
@[simp] theorem avg_sub (w₁ w₂ : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    avg T (w₁ - w₂) e = avg T w₁ e - avg T w₂ e := LinearMap.map_sub (avgL T e).toLinearMap w₁ w₂
@[simp] theorem avg_zero (e : ↥T.mesh.interiorFaces) : avg T 0 e = 0 :=
  LinearMap.map_zero (avgL T e).toLinearMap
theorem avg_ae_eq (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) : ∀ᵐ x ∂T.facetMeasure e,
    avg T w e x = (1 / 2 : ℝ) * (traceLeft T w e x + traceRight T w e x) := by
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (traceLeft T w e + traceRight T w e),
    Lp.coeFn_add (traceLeft T w e) (traceRight T w e)] with x hsm hadd
  rw [avg_def, hsm, Pi.smul_apply, hadd, Pi.add_apply, smul_eq_mul]

/-- Vector jump operator `⟦w⟧_e = ⌊w⌋_e n_e` as a CLM into `L²(e; ℝ^d)`. -/
def jumpVecL (e : ↥T.mesh.interiorFaces) :
    BrokenH1 T →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (T.facetMeasure e) :=
  ((ContinuousLinearMap.toSpanSingleton ℝ (T.faceUnitNormal e)).compLpL 2
    (T.facetMeasure e)).comp (uJumpL T e)

/-- Vector jump `⟦w⟧_e = ⌊w⌋_e n_e` of `w ∈ BrokenH1 T` across interior facet `e`. -/
def jumpVec (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (T.facetMeasure e) := jumpVecL T e w
@[simp] theorem jumpVecL_apply (e : ↥T.mesh.interiorFaces) (w : BrokenH1 T) :
    jumpVecL T e w = jumpVec T w e := by rfl
@[simp] theorem jumpVec_add (w₁ w₂ : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    jumpVec T (w₁ + w₂) e = jumpVec T w₁ e + jumpVec T w₂ e :=
  LinearMap.map_add (jumpVecL T e).toLinearMap w₁ w₂
@[simp] theorem jumpVec_smul (c : ℝ) (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    jumpVec T (c • w) e = c • jumpVec T w e := LinearMap.map_smul (jumpVecL T e).toLinearMap c w
@[simp] theorem jumpVec_sub (w₁ w₂ : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    jumpVec T (w₁ - w₂) e = jumpVec T w₁ e - jumpVec T w₂ e :=
  LinearMap.map_sub (jumpVecL T e).toLinearMap w₁ w₂
@[simp] theorem jumpVec_zero (e : ↥T.mesh.interiorFaces) : jumpVec T 0 e = 0 :=
  LinearMap.map_zero (jumpVecL T e).toLinearMap

theorem jumpVec_ae_eq (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    ∀ᵐ x ∂T.facetMeasure e, jumpVec T w e x = (uJump T w e x) • T.faceUnitNormal e := by
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ (T.faceUnitNormal e)).coeFn_compLpL
    (uJump T w e)] with x hx
  change ((ContinuousLinearMap.toSpanSingleton ℝ (T.faceUnitNormal e)).compLpL 2
    (T.facetMeasure e) (uJump T w e)) x = _
  rw [hx, ContinuousLinearMap.toSpanSingleton_apply]

theorem jumpVec_ae_eq_sum_normals (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    ∀ᵐ x ∂T.facetMeasure e, jumpVec T w e x =
      traceLeft T w e x • T.cellNormal (T.faceLeft e) (T.leftIdx e) +
      traceRight T w e x • T.cellNormal (T.faceRight e) (T.rightIdx e) := by
  filter_upwards [jumpVec_ae_eq T w e, uJump_ae_eq T w e] with x hj hu
  rw [hj, hu, T.cellNormal_right_eq_neg_left e, ← PolyhedralMesh.faceUnitNormal_def T e,
    smul_neg, sub_smul, sub_eq_add_neg]

theorem norm_jumpVec_ae_eq (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    ∀ᵐ x ∂T.facetMeasure e, ‖jumpVec T w e x‖ = |uJump T w e x| := by
  filter_upwards [jumpVec_ae_eq T w e] with x hx
  rw [hx, norm_smul, Real.norm_eq_abs, T.norm_faceUnitNormal e, mul_one]

@[simp] theorem norm_jumpVec_eq_norm_uJump (w : BrokenH1 T) (e : ↥T.mesh.interiorFaces) :
    ‖jumpVec T w e‖ = ‖uJump T w e‖ := by
  simp only [Lp.norm_def]; congr 1
  exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    ((norm_jumpVec_ae_eq T w e).mono fun _ h ↦ h.trans (Real.norm_eq_abs _).symm)

/-- Left-cell trace of `∇w` on interior facet `e` in `L²(e; ℝ^d)` as a CLM. -/
def gradTraceLeftL (e : ↥T.mesh.interiorFaces) :
    BrokenH2 T →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (T.facetMeasure e) :=
  ∑ j : Fin d, ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single j (1 : ℝ))).compLpL
    2 (T.facetMeasure e)).comp ((T.cellFacetTraceL (T.faceLeft e) (T.leftIdx e)).comp
      (BrokenH2.partialW1pL T (T.faceLeft e) j))

/-- Left-cell trace of `∇w` on interior facet `e` for `w ∈ BrokenH2 T`. -/
def gradTraceLeft (w : BrokenH2 T) (e : ↥T.mesh.interiorFaces) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (T.facetMeasure e) := gradTraceLeftL T e w

/-- Right-cell trace of `∇w` on interior facet `e` in `L²(e; ℝ^d)` as a CLM. -/
def gradTraceRightL (e : ↥T.mesh.interiorFaces) :
    BrokenH2 T →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (T.facetMeasure e) :=
  ∑ j : Fin d, ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single j (1 : ℝ))).compLpL
    2 (T.facetMeasure e)).comp ((Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by rw [one_smul, T.facetMeasure_right_eq e])).comp
        ((T.cellFacetTraceL (T.faceRight e) (T.rightIdx e)).comp
          (BrokenH2.partialW1pL T (T.faceRight e) j)))

/-- Right-cell trace of `∇w` on interior facet `e` for `w ∈ BrokenH2 T`. -/
def gradTraceRight (w : BrokenH2 T) (e : ↥T.mesh.interiorFaces) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (T.facetMeasure e) := gradTraceRightL T e w

/-- Average gradient operator `{{∇w}}_e = (1 / 2)((∇w)|_{K₁} + (∇w)|_{K₂})` as a CLM. -/
def avgGradL (e : ↥T.mesh.interiorFaces) :
    BrokenH2 T →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (T.facetMeasure e) :=
  (1 / 2 : ℝ) • (gradTraceLeftL T e + gradTraceRightL T e)

/-- Average gradient `{{∇w}}_e = (1 / 2)((∇w)|_{K₁} + (∇w)|_{K₂})` of `w ∈ BrokenH2 T`. -/
def avgGrad (w : BrokenH2 T) (e : ↥T.mesh.interiorFaces) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (T.facetMeasure e) := avgGradL T e w
theorem avgGrad_def (w : BrokenH2 T) (e : ↥T.mesh.interiorFaces) :
    avgGrad T w e = (1 / 2 : ℝ) • (gradTraceLeft T w e + gradTraceRight T w e) := by rfl
@[simp] theorem gradTraceLeftL_apply (e : ↥T.mesh.interiorFaces) (w : BrokenH2 T) :
    gradTraceLeftL T e w = gradTraceLeft T w e := by rfl
@[simp] theorem gradTraceRightL_apply (e : ↥T.mesh.interiorFaces) (w : BrokenH2 T) :
    gradTraceRightL T e w = gradTraceRight T w e := by rfl
@[simp] theorem avgGradL_apply (e : ↥T.mesh.interiorFaces) (w : BrokenH2 T) :
    avgGradL T e w = avgGrad T w e := by rfl
@[simp] theorem avgGrad_add (w₁ w₂ : BrokenH2 T) (e : ↥T.mesh.interiorFaces) :
    avgGrad T (w₁ + w₂) e = avgGrad T w₁ e + avgGrad T w₂ e :=
  LinearMap.map_add (avgGradL T e).toLinearMap w₁ w₂
@[simp] theorem avgGrad_smul (c : ℝ) (w : BrokenH2 T) (e : ↥T.mesh.interiorFaces) :
    avgGrad T (c • w) e = c • avgGrad T w e := LinearMap.map_smul (avgGradL T e).toLinearMap c w
@[simp] theorem avgGrad_sub (w₁ w₂ : BrokenH2 T) (e : ↥T.mesh.interiorFaces) :
    avgGrad T (w₁ - w₂) e = avgGrad T w₁ e - avgGrad T w₂ e :=
  LinearMap.map_sub (avgGradL T e).toLinearMap w₁ w₂
@[simp] theorem avgGrad_zero (e : ↥T.mesh.interiorFaces) : avgGrad T 0 e = 0 :=
  LinearMap.map_zero (avgGradL T e).toLinearMap

private lemma gradTrace_coord_ae_aux {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (f : Fin d → Lp ℝ 2 μ) (j : Fin d) :
    ∀ᵐ x ∂μ, ((∑ k : Fin d, (ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single k (1 : ℝ))).compLpL 2 μ (f k)) x) j = f j x := by
  have hcomp : ∀ k : Fin d, ∀ᵐ x ∂μ,
      ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))).compLpL 2 μ
        (f k)) x = f k x • EuclideanSpace.single k (1 : ℝ) := fun k ↦ by
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single k (1 : ℝ))).coeFn_compLpL (f k)] with x hx
    rw [hx, ContinuousLinearMap.toSpanSingleton_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin d)) (fun k : Fin d ↦
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))).compLpL 2 μ (f k)),
    ae_all_iff.mpr hcomp] with x hx hk
  rw [hx]; simp_rw [hk]; have h1 : (1 : ℝ) = starRingEnd ℝ 1 := by simp
  rw [← one_mul ((∑ k : Fin d, f k x • EuclideanSpace.single k (1 : ℝ)) j), h1,
    ← EuclideanSpace.inner_single_left, inner_sum]
  simp [EuclideanSpace.inner_single_left]

theorem gradTraceLeft_coord_ae (w : BrokenH2 T) (e : ↥T.mesh.interiorFaces) (j : Fin d) :
    ∀ᵐ x ∂T.facetMeasure e, (gradTraceLeft T w e x) j =
      T.cellFacetTraceL (T.faceLeft e) (T.leftIdx e)
        (BrokenH2.partialW1p T w (T.faceLeft e) j) x := by
  have heq : gradTraceLeft T w e = ∑ k : Fin d,
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))).compLpL 2
        (T.facetMeasure e) (T.cellFacetTraceL (T.faceLeft e) (T.leftIdx e)
          (BrokenH2.partialW1p T w (T.faceLeft e) k)) := by
    simp only [gradTraceLeft, gradTraceLeftL, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, BrokenH2.partialW1pL_apply]
  rw [heq]; exact gradTrace_coord_ae_aux _ j

theorem gradTraceRight_coord_ae (w : BrokenH2 T) (e : ↥T.mesh.interiorFaces) (j : Fin d) :
    ∀ᵐ x ∂T.facetMeasure e, (gradTraceRight T w e x) j =
      T.cellFacetTraceL (T.faceRight e) (T.rightIdx e)
        (BrokenH2.partialW1p T w (T.faceRight e) j) x := by
  let f : Fin d → Lp ℝ 2 (T.facetMeasure e) := fun k ↦
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by rw [one_smul, T.facetMeasure_right_eq e])
      (T.cellFacetTraceL (T.faceRight e) (T.rightIdx e)
        (BrokenH2.partialW1p T w (T.faceRight e) k))
  have heq : gradTraceRight T w e = ∑ k : Fin d,
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))).compLpL 2
        (T.facetMeasure e) (f k) := by
    simp only [gradTraceRight, gradTraceRightL, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, BrokenH2.partialW1pL_apply, f]
  filter_upwards [gradTrace_coord_ae_aux f j,
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top
      (by rw [one_smul, T.facetMeasure_right_eq e])
      (T.cellFacetTraceL (T.faceRight e) (T.rightIdx e)
        (BrokenH2.partialW1p T w (T.faceRight e) j))] with x hx hlp
  rw [heq, hx]; exact hlp

theorem avgGrad_ae_eq (w : BrokenH2 T) (e : ↥T.mesh.interiorFaces) :
    ∀ᵐ x ∂T.facetMeasure e,
      avgGrad T w e x = (1 / 2 : ℝ) • (gradTraceLeft T w e x + gradTraceRight T w e x) := by
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (gradTraceLeft T w e + gradTraceRight T w e),
    Lp.coeFn_add (gradTraceLeft T w e) (gradTraceRight T w e)] with x hsm hadd
  rw [avgGrad_def, hsm, Pi.smul_apply, hadd, Pi.add_apply]

theorem inner_jumpVec_avgGrad_ae (w : BrokenH1 T) (v : BrokenH2 T) (e : ↥T.mesh.interiorFaces) :
    ∀ᵐ x ∂T.facetMeasure e, ⟪jumpVec T w e x, avgGrad T v e x⟫_ℝ =
      uJump T w e x * ⟪T.faceUnitNormal e, avgGrad T v e x⟫_ℝ := by
  filter_upwards [jumpVec_ae_eq T w e] with x hj; rw [hj, real_inner_smul_left]

end FacetOperators

end Papers.arxiv_2410_05040

end
