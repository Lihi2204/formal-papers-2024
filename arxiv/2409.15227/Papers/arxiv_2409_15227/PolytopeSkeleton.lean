module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleon Bach, Matthias Beck, Sophie Rehberg,
   "Acyclotopes and Tocyclotopes", arXiv:2409.15227, https://arxiv.org/abs/2409.15227. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Graph.TreePacking
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import PaperLib.Combinatorics.Graph.Tree
import PaperLib.Geometry.Convex.Polytope.SimplexCriteria
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Combinatorics.Graph.Connectivity.Component

/-!
# Polytope Skeletons, Polar Face Duality, and Incidence Rank

Polyhedral geometry and graph-theoretic foundations for Section 3 (*Steinitz Graphs and Triple
Duality*) of Eleon Bach, Matthias Beck, and Sophie Rehberg, *Acyclotopes and Tocyclotopes*
(`arXiv:2409.15227v1`, lines 561–633) in Lean 4 with standard axioms.

## Main declarations

- `Papers.arxiv_2409_15227.Face₀`, `Papers.arxiv_2409_15227.Face₁`,
  `Papers.arxiv_2409_15227.Face₂`: $0$-, $1$-, and $2$-faces of $P \subset \mathbb{R}^3$.
- `Papers.arxiv_2409_15227.dualVertexFacetEquiv`, `Papers.arxiv_2409_15227.dualEdgeEquiv`,
  `Papers.arxiv_2409_15227.dualFacetVertexEquiv`: polar face equivalences between $P$ and
  $P^\circ$.
- `Papers.arxiv_2409_15227.polytopeGraph`,
  `Papers.arxiv_2409_15227.connected_polytopeGraph`: $1$-skeleton multigraph and its
  connectivity.
- `Papers.arxiv_2409_15227.linearIndependent_cols_incidenceMatrix_iff`,
  `Papers.arxiv_2409_15227.rank_incidenceMatrix_of_connected`: graphic linear independence
  and incidence matrix rank on finite multigraphs.
- `Papers.arxiv_2409_15227.Face₂.exists_unique_two_edges_and_cone`: every vertex of a facet
  in $\mathbb{R}^3$ lies in exact two edges of that facet, spanning a positive cone containing
  every intrinsic interior point of the facet.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology Matrix
open scoped Pointwise RealInnerProductSpace Matrix

namespace Papers.arxiv_2409_15227

/-! ### 1. Graded faces and polar face duality in `ℝ³` -/

section GradedFaces

/-- The `0`-faces (vertices) of a subset `P ⊆ EuclideanSpace ℝ (Fin 3)`. -/
def Face₀ (P : Set (EuclideanSpace ℝ (Fin 3))) : Type :=
  {F : Set (EuclideanSpace ℝ (Fin 3)) //
    Convex.IsFace P F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = 0}

/-- Definitional unfolding of `Face₀`. -/
theorem face₀_def (P : Set (EuclideanSpace ℝ (Fin 3))) :
    Face₀ P = {F : Set (EuclideanSpace ℝ (Fin 3)) //
      Convex.IsFace P F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = 0} := rfl

/-- The `1`-faces (edges) of a subset `P ⊆ EuclideanSpace ℝ (Fin 3)`. -/
def Face₁ (P : Set (EuclideanSpace ℝ (Fin 3))) : Type :=
  {F : Set (EuclideanSpace ℝ (Fin 3)) //
    Convex.IsFace P F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = 1}

/-- Definitional unfolding of `Face₁`. -/
theorem face₁_def (P : Set (EuclideanSpace ℝ (Fin 3))) :
    Face₁ P = {F : Set (EuclideanSpace ℝ (Fin 3)) //
      Convex.IsFace P F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = 1} := rfl

/-- The `2`-faces (facets) of a subset `P ⊆ EuclideanSpace ℝ (Fin 3)`. -/
def Face₂ (P : Set (EuclideanSpace ℝ (Fin 3))) : Type :=
  {F : Set (EuclideanSpace ℝ (Fin 3)) // Convex.IsFacet P F}

/-- Definitional unfolding of `Face₂`. -/
theorem face₂_def (P : Set (EuclideanSpace ℝ (Fin 3))) :
    Face₂ P = {F : Set (EuclideanSpace ℝ (Fin 3)) // Convex.IsFacet P F} := rfl

/-- For any origin-interior subset `P ⊆ EuclideanSpace ℝ (Fin 3)`, `vectorSpan ℝ P` has
dimension `3`. -/
theorem finrank_vectorSpan_eq_three {P : Set (EuclideanSpace ℝ (Fin 3))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P) :
    Module.finrank ℝ (vectorSpan ℝ P) = 3 := by
  have htop : vectorSpan ℝ P = ⊤ := by
    rw [← direction_affineSpan,
      (AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨0, subset_affineSpan ℝ P (interior_subset h0)⟩).mpr
        (isOpen_interior.affineSpan_eq_top ⟨0, h0⟩ |> fun h ↦
          eq_top_iff.mpr (h.symm.le.trans (affineSpan_mono ℝ interior_subset)))]
  rw [htop, finrank_top, finrank_euclideanSpace_fin]

/-- For an origin-interior polytope in `ℝ³`, `2`-faces coincide with nonempty faces of direction
rank `2`. -/
theorem isFacet_iff_finrank_two {P F : Set (EuclideanSpace ℝ (Fin 3))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P) :
    Convex.IsFacet P F ↔
      Convex.IsFace P F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2 := by
  rw [Convex.isFacet_iff_finrank_vectorSpan, finrank_vectorSpan_eq_three h0]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Finite type structure on `0`-faces of a convex polytope. -/
@[instance_reducible]
noncomputable def fintypeFace₀ {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) : Fintype (Face₀ P) :=
  (hP.finite_faces.subset (fun _ h ↦ h.1 :
    {F : Set (EuclideanSpace ℝ (Fin 3)) |
      Convex.IsFace P F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = 0} ⊆
    {F | Convex.IsFace P F})).fintype

/-- Finite type structure on `1`-faces of a convex polytope. -/
@[instance_reducible]
noncomputable def fintypeFace₁ {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) : Fintype (Face₁ P) :=
  (hP.finite_faces.subset (fun _ h ↦ h.1 :
    {F : Set (EuclideanSpace ℝ (Fin 3)) |
      Convex.IsFace P F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = 1} ⊆
    {F | Convex.IsFace P F})).fintype

/-- Finite type structure on `2`-faces of a convex polytope. -/
@[instance_reducible]
noncomputable def fintypeFace₂ {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) : Fintype (Face₂ P) :=
  hP.finite_facets.fintype

/-- The unique vertex point of a `0`-face `v : Face₀ P`. -/
noncomputable def Face₀.pt {P : Set (EuclideanSpace ℝ (Fin 3))} (v : Face₀ P) :
    EuclideanSpace ℝ (Fin 3) :=
  v.2.2.1.some

/-- Definitional unfolding of `Face₀.pt`. -/
theorem Face₀.pt_def {P : Set (EuclideanSpace ℝ (Fin 3))} (v : Face₀ P) :
    v.pt = v.2.2.1.some := rfl

/-- Every `0`-face equals the singleton `{v.pt}`. -/
theorem face₀_eq_singleton {P : Set (EuclideanSpace ℝ (Fin 3))} (v : Face₀ P) :
    v.1 = {v.pt} := by
  have hsub : v.1.Subsingleton :=
    (Convex.affineDim_eq_zero_iff_subsingleton (P := v.1)).mp v.2.2.2
  ext x
  exact ⟨fun hx ↦ mem_singleton_iff.mpr (hsub hx v.2.2.1.some_mem),
    fun hx ↦ (mem_singleton_iff.mp hx) ▸ v.2.2.1.some_mem⟩

@[simp]
theorem Face₀.pt_mem {P : Set (EuclideanSpace ℝ (Fin 3))} (v : Face₀ P) :
    v.pt ∈ v.1 :=
  v.2.2.1.some_mem

theorem Face₀.pt_mem_polytope {P : Set (EuclideanSpace ℝ (Fin 3))} (v : Face₀ P) :
    v.pt ∈ P :=
  v.2.1.subset v.pt_mem

theorem Face₀.pt_mem_extremePoints {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (v : Face₀ P) :
    v.pt ∈ P.extremePoints ℝ := by
  have hface : Convex.IsFace P {v.pt} := face₀_eq_singleton v ▸ v.2.1
  exact isExtreme_singleton.mp ((hP.isFace_iff_isExtreme (convex_singleton v.pt)).mp hface)

theorem Face₀.pt_injective {P : Set (EuclideanSpace ℝ (Fin 3))} :
    Function.Injective (Face₀.pt (P := P)) := by
  intro u v huv
  apply Subtype.ext
  rw [face₀_eq_singleton u, face₀_eq_singleton v, huv]

@[simp, grind =]
theorem Face₀.singleton_sub_iff {P : Set (EuclideanSpace ℝ (Fin 3))}
    (v : Face₀ P) {S : Set (EuclideanSpace ℝ (Fin 3))} :
    v.1 ⊆ S ↔ v.pt ∈ S := by
  rw [face₀_eq_singleton v, singleton_subset_iff]

/-- Canonical equivalence between `0`-faces of a convex polytope `P` and `P.extremePoints ℝ`. -/
noncomputable def face₀EquivExtremePoints {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) : Face₀ P ≃ P.extremePoints ℝ where
  toFun v := ⟨v.pt, v.pt_mem_extremePoints hP⟩
  invFun x :=
    ⟨{x.1},
      (hP.isFace_iff_isExtreme (convex_singleton x.1)).mpr (isExtreme_singleton.mpr x.2),
      singleton_nonempty x.1,
      by rw [vectorSpan_singleton, finrank_bot]⟩
  left_inv v := Subtype.ext (face₀_eq_singleton v).symm
  right_inv x := Subtype.ext (mem_singleton_iff.mp (Set.singleton_nonempty x.1).some_mem)

@[simp, grind =]
theorem coe_face₀EquivExtremePoints_apply {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (v : Face₀ P) :
    (face₀EquivExtremePoints hP v : EuclideanSpace ℝ (Fin 3)) = v.pt := rfl

private lemma eq_or_eq_of_mem_extremePoints_finrank_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hdim : Module.finrank ℝ (vectorSpan ℝ S) ≤ 1) {v₁ v₂ w : E}
    (hv₁ : v₁ ∈ S.extremePoints ℝ) (hv₂ : v₂ ∈ S.extremePoints ℝ) (hw : w ∈ S.extremePoints ℝ)
    (h12 : v₁ ≠ v₂) : w = v₁ ∨ w = v₂ := by
  by_contra hne; push Not at hne
  have hsub1 : v₂ - v₁ ∈ vectorSpan ℝ S := vsub_mem_vectorSpan ℝ hv₂.1 hv₁.1
  have hne1 : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have hpos : 0 < Module.finrank ℝ (vectorSpan ℝ S) :=
    Module.finrank_pos_iff.mpr ⟨⟨⟨v₂ - v₁, hsub1⟩, 0, Subtype.coe_ne_coe.mp hne1⟩⟩
  have hspan : Submodule.span ℝ {v₂ - v₁} = vectorSpan ℝ S :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hsub1))
      (by rw [finrank_span_singleton hne1]; omega)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ vsub_mem_vectorSpan ℝ hw.1 hv₁.1)
  have hw_eq : w = v₁ + t • (v₂ - v₁) := eq_add_of_sub_eq' ht.symm
  have ht0 : t ≠ 0 := fun h0 ↦ hne.1 (by rw [hw_eq, h0, zero_smul, add_zero])
  have ht1 : t ≠ 1 := fun h1 ↦ hne.2 (by rw [hw_eq, h1, one_smul, add_sub_cancel])
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · have h1mt : 0 < 1 - t := by linarith
    refine hne.1 (hv₁.2 hw.1 hv₂.1 ⟨(1 - t)⁻¹, (-t) * (1 - t)⁻¹, inv_pos.mpr h1mt,
      mul_pos (neg_pos.mpr ht_neg) (inv_pos.mpr h1mt), by field_simp; ring, ?_⟩)
    rw [hw_eq]; have hc1 : (1 - t)⁻¹ * (1 - t) = 1 := inv_mul_cancel₀ h1mt.ne'
    have hc2 : (1 - t)⁻¹ * t + (-t) * (1 - t)⁻¹ = 0 := by ring
    calc (1 - t)⁻¹ • (v₁ + t • (v₂ - v₁)) + ((-t) * (1 - t)⁻¹) • v₂
        = ((1 - t)⁻¹ * (1 - t)) • v₁ + ((1 - t)⁻¹ * t + (-t) * (1 - t)⁻¹) • v₂ := by module
      _ = v₁ := by rw [hc1, hc2]; simp
  · rcases lt_or_gt_of_ne ht1 with ht_lt1 | ht_gt1
    · exact hne.1 (hw.2 hv₁.1 hv₂.1
        ⟨1 - t, t, sub_pos.mpr ht_lt1, ht_pos, sub_add_cancel 1 t, by rw [hw_eq]; module⟩).symm
    · refine h12 (hv₂.2 hv₁.1 hw.1 ⟨1 - t⁻¹, t⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ ht_gt1),
        inv_pos.mpr ht_pos, sub_add_cancel 1 t⁻¹, ?_⟩)
      rw [hw_eq, smul_add, smul_smul, smul_sub, inv_mul_cancel₀ ht_pos.ne']; module

/-- Every nonempty `1`-dimensional convex polytope has exact two distinct extreme points. -/
theorem exists_ne_extremePoints_of_finrank_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : Convex.IsPolytope S) (hSne : S.Nonempty)
    (hdim : Module.finrank ℝ (vectorSpan ℝ S) = 1) :
    ∃ a b : E, a ≠ b ∧ a ∈ S.extremePoints ℝ ∧ b ∈ S.extremePoints ℝ ∧
      S.extremePoints ℝ = {a, b} := by
  classical
  have hfin := hS.extremePoints_finite
  have hne : (S.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hSne.ne_empty (by rw [hS.convexHull_extremePoints, hemp, convexHull_empty])
  obtain ⟨a, ha⟩ := hne
  have hex_b : ∃ b ∈ S.extremePoints ℝ, b ≠ a := by
    by_contra hall; push Not at hall
    have hsub : S.extremePoints ℝ ⊆ {a} := fun x hx ↦ mem_singleton_iff.mpr (hall x hx)
    have hSeq : S = {a} := Subset.antisymm
      (by rw [hS.convexHull_extremePoints]; exact (convexHull_mono hsub).trans (by simp))
      (singleton_subset_iff.mpr (extremePoints_subset ha))
    rw [hSeq, vectorSpan_singleton, finrank_bot] at hdim
    omega
  obtain ⟨b, hb, hba⟩ := hex_b
  refine ⟨a, b, hba.symm, ha, hb, Subset.antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)⟩
  · rcases eq_or_eq_of_mem_extremePoints_finrank_le_one hdim.le ha hb hw hba.symm with hwa | hwb
    · rw [hwa]; exact mem_insert a {b}
    · rw [hwb]; exact mem_insert_of_mem a (mem_singleton b)
  · rcases hw with hwa | hwb
    · rw [hwa]; exact ha
    · rw [mem_singleton_iff.mp hwb]; exact hb

/-- Every `1`-face `e` of a convex polytope `P` has two distinct endpoint vertices `u ≠ v : Face₀ P`
such that `e.1 = convexHull ℝ {u.pt, v.pt}` and `w.1 ⊆ e.1 ↔ w = u ∨ w = v`. -/
theorem Face₁.exists_endpoints {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (e : Face₁ P) :
    ∃ u v : Face₀ P, u ≠ v ∧ e.1 = convexHull ℝ {u.pt, v.pt} ∧
      ∀ w : Face₀ P, w.1 ⊆ e.1 ↔ w = u ∨ w = v := by
  obtain ⟨a, b, hab, ha, hb, hext⟩ :=
    exists_ne_extremePoints_of_finrank_eq_one (hP.of_isFace e.2.1) e.2.2.1 e.2.2.2
  have haP : a ∈ P.extremePoints ℝ := (e.2.1.extremePoints_eq ▸ ha).1
  have hbP : b ∈ P.extremePoints ℝ := (e.2.1.extremePoints_eq ▸ hb).1
  let u : Face₀ P := (face₀EquivExtremePoints hP).symm ⟨a, haP⟩
  let v : Face₀ P := (face₀EquivExtremePoints hP).symm ⟨b, hbP⟩
  have hu_pt : u.pt = a :=
    congrArg Subtype.val ((face₀EquivExtremePoints hP).apply_symm_apply ⟨a, haP⟩)
  have hv_pt : v.pt = b :=
    congrArg Subtype.val ((face₀EquivExtremePoints hP).apply_symm_apply ⟨b, hbP⟩)
  have huv : u ≠ v := fun h ↦ hab (hu_pt ▸ hv_pt ▸ congrArg Face₀.pt h)
  have he_eq : e.1 = convexHull ℝ {u.pt, v.pt} := by
    rw [hu_pt, hv_pt, ← hext]
    exact (hP.of_isFace e.2.1).convexHull_extremePoints
  refine ⟨u, v, huv, he_eq, fun w ↦ ?_⟩
  rw [Face₀.singleton_sub_iff]
  refine ⟨fun hw_e ↦ ?_, fun hwu ↦ ?_⟩
  · have hw_ext : w.pt ∈ e.1.extremePoints ℝ :=
      e.2.1.extremePoints_eq ▸ ⟨w.pt_mem_extremePoints hP, hw_e⟩
    rw [hext] at hw_ext
    rcases hw_ext with hwa | hwb
    · exact Or.inl (Face₀.pt_injective (hwa.trans hu_pt.symm))
    · exact Or.inr (Face₀.pt_injective ((mem_singleton_iff.mp hwb).trans hv_pt.symm))
  · rcases hwu with rfl | rfl
    · rw [hu_pt]; exact (e.2.1.extremePoints_eq ▸ ha).2
    · rw [hv_pt]; exact (e.2.1.extremePoints_eq ▸ hb).2

private lemma dualFace_nonempty_of_ne_self {P F : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (hF : Convex.IsFace P F) (hFP : F ≠ P) :
    (Convex.dualFace (InnerProductSpace.oneSidedPolar P) F).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hinv := Convex.dualFace_dualFace_of_zero_mem_interior hP h0 hF
  rw [hemp, Convex.dualFace_empty] at hinv
  exact hFP hinv.symm

private lemma dualFace_ne_self_of_nonempty {P F : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (hF : Convex.IsFace P F) (hFne : F.Nonempty) :
    Convex.dualFace (InnerProductSpace.oneSidedPolar P) F ≠
      InnerProductSpace.oneSidedPolar P := by
  let P' := InnerProductSpace.oneSidedPolar P
  intro heq
  have hinv := congrArg (Convex.dualFace P) heq
  rw [Convex.dualFace_dualFace_of_zero_mem_interior hP h0 hF] at hinv
  have hdp : Convex.dualFace P P' = ∅ := by
    ext x
    simp only [Convex.mem_dualFace_iff, Set.mem_empty_iff_false, iff_false, not_and, not_forall]
    exact fun _ ↦ ⟨0, InnerProductSpace.zero_mem_oneSidedPolar P, by simp⟩
  exact hFne.ne_empty (hinv.trans hdp)

private lemma finrank_vectorSpan_dualFace_add_le
    {P F : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (hF : Convex.IsFace P F) (hFne : F.Nonempty) (hFP : F ≠ P) :
    Module.finrank ℝ (vectorSpan ℝ F) +
      Module.finrank ℝ (vectorSpan ℝ (Convex.dualFace (InnerProductSpace.oneSidedPolar P) F)) ≤
        2 := by
  let P' := InnerProductSpace.oneSidedPolar P
  let F' := Convex.dualFace P' F
  obtain ⟨x₀, hx₀⟩ := hFne
  obtain ⟨y₀, hy₀⟩ := dualFace_nonempty_of_ne_self hP h0 hF hFP
  have hpair : ∀ x ∈ F, ∀ y ∈ F', ⟪x, y⟫ = 1 := fun x hx y hy ↦
    (Convex.mem_dualFace_iff.mp hy).2 x hx
  have hF'_orth : vectorSpan ℝ F' ≤ (vectorSpan ℝ F)ᗮ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    intro u hu
    rw [vectorSpan_def] at hu
    refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
      (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
      (fun r u₁ _ h₁ ↦ by rw [real_inner_smul_left, h₁, mul_zero]) hu
    obtain ⟨p, hp, q, hq, rfl⟩ := Set.mem_vsub.mp hz
    simp only [vsub_eq_sub, inner_sub_left, inner_sub_right,
      hpair p hp a ha, hpair p hp b hb, hpair q hq a ha, hpair q hq b hb]
    ring
  have hy₀_orth : y₀ ∈ (vectorSpan ℝ F)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [vectorSpan_def] at hu
    refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
      (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
      (fun r u₁ _ h₁ ↦ by rw [real_inner_smul_left, h₁, mul_zero]) hu
    obtain ⟨p, hp, q, hq, rfl⟩ := Set.mem_vsub.mp hz
    rw [vsub_eq_sub, inner_sub_left, hpair p hp y₀ hy₀, hpair q hq y₀ hy₀, sub_self]
  have hy₀_not : y₀ ∉ vectorSpan ℝ F' := by
    intro hmem
    rw [vectorSpan_def] at hmem
    have hzero : ⟪x₀, y₀⟫ = 0 := by
      refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
        (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [inner_add_right, h₁, h₂, add_zero])
        (fun r u₁ _ h₁ ↦ by rw [real_inner_smul_right, h₁, mul_zero]) hmem
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_vsub.mp hz
      rw [vsub_eq_sub, inner_sub_right, hpair x₀ hx₀ a ha, hpair x₀ hx₀ b hb, sub_self]
    have hone := hpair x₀ hx₀ y₀ hy₀
    linarith
  have hy₀_ne : y₀ ≠ 0 := fun h ↦ by
    have hone := hpair x₀ hx₀ y₀ hy₀
    rw [h, inner_zero_right] at hone
    linarith
  have hdisj : Disjoint (vectorSpan ℝ F') (Submodule.span ℝ {y₀}) :=
    Submodule.disjoint_span_singleton.mpr fun h ↦ False.elim (hy₀_not h)
  have hsup_le : vectorSpan ℝ F' ⊔ Submodule.span ℝ {y₀} ≤ (vectorSpan ℝ F)ᗮ :=
    sup_le hF'_orth (Submodule.span_le.mpr (singleton_subset_iff.mpr hy₀_orth))
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ F') (Submodule.span ℝ {y₀})
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hy₀_ne] at hsum
  have hmono := Submodule.finrank_mono hsup_le
  have horth := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ F)
  rw [finrank_euclideanSpace_fin] at horth
  change Module.finrank ℝ (vectorSpan ℝ F) + Module.finrank ℝ (vectorSpan ℝ F') ≤ 2
  omega

private lemma finrank_vectorSpan_dualFace_eq
    {P F : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (hF : Convex.IsFace P F) (hFne : F.Nonempty) (hFP : F ≠ P) :
    Module.finrank ℝ (vectorSpan ℝ (Convex.dualFace (InnerProductSpace.oneSidedPolar P) F)) =
      2 - Module.finrank ℝ (vectorSpan ℝ F) := by
  set P' := InnerProductSpace.oneSidedPolar P
  obtain ⟨hP'_poly, -, -⟩ := Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  set dF := Module.finrank ℝ (vectorSpan ℝ F)
  set dF' := Module.finrank ℝ (vectorSpan ℝ (Convex.dualFace P' F))
  have hup : dF + dF' ≤ 2 := finrank_vectorSpan_dualFace_add_le hP h0 hF hFne hFP
  have hdimP : Convex.affineDim P = 3 := finrank_vectorSpan_eq_three h0
  have hltP : dF < 3 := by
    have hlt := Convex.affineDim_lt_of_isFace_ne hP.convex hF hFne hFP
    rw [hdimP] at hlt
    exact hlt
  have hlt_dual : ∀ {A B : Set (EuclideanSpace ℝ (Fin 3))},
      Convex.IsFace P A → Convex.IsFace P B → B ≠ P → A ⊂ B →
      Module.finrank ℝ (vectorSpan ℝ (Convex.dualFace P' B)) <
        Module.finrank ℝ (vectorSpan ℝ (Convex.dualFace P' A)) := by
    intro A B hA hB hBP hAB
    have hA' : Convex.IsFace P' (Convex.dualFace P' A) :=
      Convex.isFace_dualFace_of_isPolytope hP hA
    have hB' : Convex.IsFace P' (Convex.dualFace P' B) :=
      Convex.isFace_dualFace_of_isPolytope hP hB
    have hB'ne : (Convex.dualFace P' B).Nonempty := dualFace_nonempty_of_ne_self hP h0 hB hBP
    have hsub : Convex.dualFace P' B ⊆ Convex.dualFace P' A :=
      Convex.dualFace_antitone P' hAB.subset
    have hne : Convex.dualFace P' B ≠ Convex.dualFace P' A := fun heq ↦ by
      have hinv := congrArg (Convex.dualFace P) heq
      rw [Convex.dualFace_dualFace_of_zero_mem_interior hP h0 hB,
        Convex.dualFace_dualFace_of_zero_mem_interior hP h0 hA] at hinv
      exact hAB.ne hinv.symm
    exact Convex.affineDim_lt_of_isFace_ne (hA'.convex hP'_poly.convex)
      (IsExposed.mono hB' hA'.subset hsub) hB'ne hne
  rcases Nat.lt_trichotomy dF 1 with h0dim | h1dim | h2dim
  · have h0eq : dF = 0 := by omega
    obtain ⟨F₁, hFF₁, hF₁⟩ := Convex.exists_isKFace_succ_of_isKFace hP
      ⟨hF, hFne, h0eq⟩ (by rw [hdimP]; omega)
    obtain ⟨F₂, hF₁F₂, hF₂⟩ := Convex.exists_isKFace_succ_of_isKFace hP
      hF₁ (by rw [hdimP]; omega)
    have hss01 : F ⊂ F₁ := ssubset_iff_subset_ne.mpr ⟨hFF₁, fun h ↦ by
      have := hF₁.2.2; rw [← h] at this; change dF = 1 at this; omega⟩
    have hss12 : F₁ ⊂ F₂ := ssubset_iff_subset_ne.mpr ⟨hF₁F₂, fun h ↦ by
      have := hF₂.2.2; rw [← h, hF₁.2.2] at this; omega⟩
    have hF₂P : F₂ ≠ P := fun h ↦ by
      have := hF₂.2.2; rw [h] at this; change Convex.affineDim P = 2 at this; omega
    set d₁ := Module.finrank ℝ (vectorSpan ℝ (Convex.dualFace P' F₁))
    set d₂ := Module.finrank ℝ (vectorSpan ℝ (Convex.dualFace P' F₂))
    have hlt1 : d₁ < dF' := hlt_dual hF hF₁.1 (fun h ↦ by
      have := hF₁.2.2; rw [h] at this; change Convex.affineDim P = 1 at this; omega) hss01
    have hlt2 : d₂ < d₁ := hlt_dual hF₁.1 hF₂.1 hF₂P hss12
    omega
  · obtain ⟨v, hv⟩ : (F.extremePoints ℝ).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hFne.ne_empty
        (by rw [(hP.of_isFace hF).convexHull_extremePoints, hemp, convexHull_empty])
    have hvP : v ∈ P.extremePoints ℝ := (hF.extremePoints_eq ▸ hv).1
    have hv_face : Convex.IsFace P {v} :=
      (hP.isFace_iff_isExtreme (convex_singleton v)).mpr (isExtreme_singleton.mpr hvP)
    have hss_v : {v} ⊂ F := ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hv.1, fun h ↦ by
      have h0v : Module.finrank ℝ (vectorSpan ℝ ({v} : Set _)) = 0 := by simp
      rw [h] at h0v; change dF = 0 at h0v; omega⟩
    obtain ⟨F₂, hFF₂, hF₂⟩ := Convex.exists_isKFace_succ_of_isKFace hP
      ⟨hF, hFne, h1dim⟩ (by rw [hdimP]; omega)
    have hss_2 : F ⊂ F₂ := ssubset_iff_subset_ne.mpr ⟨hFF₂, fun h ↦ by
      have := hF₂.2.2; rw [← h] at this; change dF = 2 at this; omega⟩
    have hF₂P : F₂ ≠ P := fun h ↦ by
      have := hF₂.2.2; rw [h] at this; exact absurd (hdimP.symm.trans this) (by decide)
    set dv' := Module.finrank ℝ (vectorSpan ℝ (Convex.dualFace P' {v}))
    set d₂ := Module.finrank ℝ (vectorSpan ℝ (Convex.dualFace P' F₂))
    have hlt1 : dF' < dv' := hlt_dual hv_face hF hFP hss_v
    have hlt2 : d₂ < dF' := hlt_dual hF hF₂.1 hF₂P hss_2
    have hup_v : Module.finrank ℝ (vectorSpan ℝ ({v} : Set _)) + dv' ≤ 2 :=
      finrank_vectorSpan_dualFace_add_le hP h0 hv_face (singleton_nonempty v)
        (fun h ↦ by have h0v : Convex.affineDim ({v} : Set _) = 0 := by simp
                    rw [h, hdimP] at h0v; exact absurd h0v (by decide))
    omega
  · have h2eq : dF = 2 := by omega
    have hfac : Convex.IsFacet P F := (isFacet_iff_finrank_two h0).mpr ⟨hF, hFne, h2eq⟩
    obtain ⟨v, -, hv_eq⟩ :=
      Convex.exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP h0 hfac
    have hdv : dF' = 0 := by
      dsimp [dF']
      rw [hv_eq, vectorSpan_singleton, finrank_bot]
    omega

/-- Polar bijection `Face₀ P ≃ Face₂ P°` sending each vertex `{v}` to its dual facet on `P°`. -/
noncomputable def dualVertexFacetEquiv {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P) :
    Face₀ P ≃ Face₂ (InnerProductSpace.oneSidedPolar P) :=
  let P' := InnerProductSpace.oneSidedPolar P
  have hpol := Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  { toFun := fun v ↦
      ⟨Convex.dualFace P' v.1, by
        have hvP : v.1 ≠ P := fun h ↦ by
          have := v.2.2.2; rw [h, finrank_vectorSpan_eq_three h0] at this; omega
        rw [isFacet_iff_finrank_two hpol.2.1]
        refine ⟨Convex.isFace_dualFace_of_isPolytope hP v.2.1,
          dualFace_nonempty_of_ne_self hP h0 v.2.1 hvP, ?_⟩
        rw [finrank_vectorSpan_dualFace_eq hP h0 v.2.1 v.2.2.1 hvP, v.2.2.2]⟩
    invFun := fun F' ↦
      ⟨Convex.dualFace P F'.1, by
        have hF'P' : F'.1 ≠ P' := F'.2.ne
        have hface : Convex.IsFace P (Convex.dualFace P F'.1) := by
          have h := Convex.isFace_dualFace_of_isPolytope hpol.1 F'.2.isFace
          rwa [hpol.2.2] at h
        have hne : (Convex.dualFace P F'.1).Nonempty := by
          have h := dualFace_nonempty_of_ne_self hpol.1 hpol.2.1 F'.2.isFace hF'P'
          rwa [hpol.2.2] at h
        have hdim : Module.finrank ℝ (vectorSpan ℝ (Convex.dualFace P F'.1)) = 0 := by
          have h := finrank_vectorSpan_dualFace_eq hpol.1 hpol.2.1 F'.2.isFace F'.2.nonempty hF'P'
          rw [hpol.2.2] at h
          have hF'dim : Module.finrank ℝ (vectorSpan ℝ F'.1) = 2 :=
            ((isFacet_iff_finrank_two hpol.2.1).mp F'.2).2.2
          omega
        exact ⟨hface, hne, hdim⟩⟩
    left_inv := fun v ↦ Subtype.ext (Convex.dualFace_dualFace_of_zero_mem_interior hP h0 v.2.1)
    right_inv := fun F' ↦ Subtype.ext <| by
      have h := Convex.dualFace_dualFace_of_zero_mem_interior hpol.1 hpol.2.1 F'.2.isFace
      rwa [hpol.2.2] at h }

/-- Polar bijection `Face₁ P ≃ Face₁ P°` sending each edge of `P` to its dual edge on `P°`. -/
noncomputable def dualEdgeEquiv {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P) :
    Face₁ P ≃ Face₁ (InnerProductSpace.oneSidedPolar P) :=
  let P' := InnerProductSpace.oneSidedPolar P
  have hpol := Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  { toFun := fun e ↦
      ⟨Convex.dualFace P' e.1, by
        have heP : e.1 ≠ P := fun h ↦ by
          have := e.2.2.2; rw [h, finrank_vectorSpan_eq_three h0] at this; omega
        refine ⟨Convex.isFace_dualFace_of_isPolytope hP e.2.1,
          dualFace_nonempty_of_ne_self hP h0 e.2.1 heP, ?_⟩
        rw [finrank_vectorSpan_dualFace_eq hP h0 e.2.1 e.2.2.1 heP, e.2.2.2]⟩
    invFun := fun e' ↦
      ⟨Convex.dualFace P e'.1, by
        have he'P' : e'.1 ≠ P' := fun h ↦ by
          have := e'.2.2.2; rw [h, finrank_vectorSpan_eq_three hpol.2.1] at this; omega
        have hface : Convex.IsFace P (Convex.dualFace P e'.1) := by
          have h := Convex.isFace_dualFace_of_isPolytope hpol.1 e'.2.1
          rwa [hpol.2.2] at h
        have hne : (Convex.dualFace P e'.1).Nonempty := by
          have h := dualFace_nonempty_of_ne_self hpol.1 hpol.2.1 e'.2.1 he'P'
          rwa [hpol.2.2] at h
        have hdim : Module.finrank ℝ (vectorSpan ℝ (Convex.dualFace P e'.1)) = 1 := by
          have h := finrank_vectorSpan_dualFace_eq hpol.1 hpol.2.1 e'.2.1 e'.2.2.1 he'P'
          rw [hpol.2.2, e'.2.2.2] at h
          exact h
        exact ⟨hface, hne, hdim⟩⟩
    left_inv := fun e ↦ Subtype.ext (Convex.dualFace_dualFace_of_zero_mem_interior hP h0 e.2.1)
    right_inv := fun e' ↦ Subtype.ext <| by
      have h := Convex.dualFace_dualFace_of_zero_mem_interior hpol.1 hpol.2.1 e'.2.1
      rwa [hpol.2.2] at h }

/-- Polar bijection `Face₂ P ≃ Face₀ P°` sending each facet of `P` to its dual vertex on `P°`. -/
noncomputable def dualFacetVertexEquiv {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P) :
    Face₂ P ≃ Face₀ (InnerProductSpace.oneSidedPolar P) :=
  let P' := InnerProductSpace.oneSidedPolar P
  have hpol := Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  { toFun := fun F ↦
      ⟨Convex.dualFace P' F.1, by
        have hFP : F.1 ≠ P := F.2.ne
        refine ⟨Convex.isFace_dualFace_of_isPolytope hP F.2.isFace,
          dualFace_nonempty_of_ne_self hP h0 F.2.isFace hFP, ?_⟩
        rw [finrank_vectorSpan_dualFace_eq hP h0 F.2.isFace F.2.nonempty hFP,
          ((isFacet_iff_finrank_two h0).mp F.2).2.2]⟩
    invFun := fun v' ↦
      ⟨Convex.dualFace P v'.1, by
        have hv'P' : v'.1 ≠ P' := fun h ↦ by
          have := v'.2.2.2; rw [h, finrank_vectorSpan_eq_three hpol.2.1] at this; omega
        rw [isFacet_iff_finrank_two h0]
        have hface : Convex.IsFace P (Convex.dualFace P v'.1) := by
          have h := Convex.isFace_dualFace_of_isPolytope hpol.1 v'.2.1
          rwa [hpol.2.2] at h
        have hne : (Convex.dualFace P v'.1).Nonempty := by
          have h := dualFace_nonempty_of_ne_self hpol.1 hpol.2.1 v'.2.1 hv'P'
          rwa [hpol.2.2] at h
        have hdim : Module.finrank ℝ (vectorSpan ℝ (Convex.dualFace P v'.1)) = 2 := by
          have h := finrank_vectorSpan_dualFace_eq hpol.1 hpol.2.1 v'.2.1 v'.2.2.1 hv'P'
          rw [hpol.2.2, v'.2.2.2] at h
          exact h
        exact ⟨hface, hne, hdim⟩⟩
    left_inv := fun F ↦ Subtype.ext (Convex.dualFace_dualFace_of_zero_mem_interior hP h0 F.2.isFace)
    right_inv := fun v' ↦ Subtype.ext <| by
      have h := Convex.dualFace_dualFace_of_zero_mem_interior hpol.1 hpol.2.1 v'.2.1
      rwa [hpol.2.2] at h }

@[simp, grind =]
theorem coe_dualVertexFacetEquiv_apply {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P) (v : Face₀ P) :
    (dualVertexFacetEquiv hP h0 v).1 =
      Convex.dualFace (InnerProductSpace.oneSidedPolar P) v.1 := rfl

@[simp, grind =]
theorem coe_dualEdgeEquiv_apply {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P) (e : Face₁ P) :
    (dualEdgeEquiv hP h0 e).1 =
      Convex.dualFace (InnerProductSpace.oneSidedPolar P) e.1 := rfl

@[simp, grind =]
theorem coe_dualFacetVertexEquiv_apply {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P) (F : Face₂ P) :
    (dualFacetVertexEquiv hP h0 F).1 =
      Convex.dualFace (InnerProductSpace.oneSidedPolar P) F.1 := rfl

/-- Polar incidence reversal between edges of `P` and facets of `P` (vertices of `P°`). -/
theorem edge_subset_facet_iff_dual {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (e : Face₁ P) (F : Face₂ P) :
    e.1 ⊆ F.1 ↔ (dualFacetVertexEquiv hP h0 F).1 ⊆ (dualEdgeEquiv hP h0 e).1 := by
  refine ⟨fun h ↦ Convex.dualFace_antitone _ h, fun h ↦ ?_⟩
  have hrev := Convex.dualFace_antitone P h
  rwa [coe_dualFacetVertexEquiv_apply, coe_dualEdgeEquiv_apply,
    Convex.dualFace_dualFace_of_zero_mem_interior hP h0 F.2.isFace,
    Convex.dualFace_dualFace_of_zero_mem_interior hP h0 e.2.1] at hrev

end GradedFaces

/-! ### 2. The `1`-skeleton multigraph, connectivity, and incidence linear independence -/

section OneSkeleton

open scoped Graph

/-- The `1`-skeleton multigraph of a convex polytope `P ⊆ EuclideanSpace ℝ (Fin 3)` with vertex set
`Face₀ P` and edge set `Face₁ P`. -/
noncomputable def polytopeGraph {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) : Graph (Face₀ P) (Face₁ P) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := u ≠ v ∧ u.1 ⊆ e.1 ∧ v.1 ⊆ e.1
  isLink_symm _ _ := ⟨fun _ _ ⟨hne, hu, hv⟩ ↦ ⟨hne.symm, hv, hu⟩⟩
  eq_or_eq_of_isLink_of_isLink e x y v w hxy hvw := by
    obtain ⟨a, b, hab, -, hend⟩ := e.exists_endpoints hP
    rcases (hend x).mp hxy.2.1 with rfl | rfl <;>
      rcases (hend v).mp hvw.2.1 with rfl | rfl <;>
      rcases (hend w).mp hvw.2.2 with rfl | rfl <;>
      simp_all
  edge_mem_iff_exists_isLink e := by
    obtain ⟨u, v, huv, -, hend⟩ := e.exists_endpoints hP
    exact ⟨fun _ ↦ ⟨u, v, huv, (hend u).mpr (Or.inl rfl), (hend v).mpr (Or.inr rfl)⟩,
      fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

@[simp]
theorem polytopeGraph_vertexSet {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) : V(polytopeGraph hP) = Set.univ := rfl

@[simp]
theorem polytopeGraph_edgeSet {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) : E(polytopeGraph hP) = Set.univ := rfl

@[simp, grind =]
theorem polytopeGraph_isLink_iff {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (e : Face₁ P) (u v : Face₀ P) :
    (polytopeGraph hP).IsLink e u v ↔ u ≠ v ∧ u.1 ⊆ e.1 ∧ v.1 ⊆ e.1 := Iff.rfl

instance instLooplessPolytopeGraph {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) : (polytopeGraph hP).Loopless :=
  ⟨fun _ _ h ↦ h.1 rfl⟩

/-- Every `1`-face `e` of an origin-interior `3`-polytope `P` lies in exact two facets of `P`. -/
theorem Face₁.exists_facets {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (e : Face₁ P) :
    ∃ F₁ F₂ : Face₂ P, F₁ ≠ F₂ ∧ ∀ F : Face₂ P, e.1 ⊆ F.1 ↔ F = F₁ ∨ F = F₂ := by
  have hpol := Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  let e' := dualEdgeEquiv hP h0 e
  obtain ⟨u', v', huv', -, hend'⟩ := e'.exists_endpoints hpol.1
  let equivF := dualFacetVertexEquiv hP h0
  refine ⟨equivF.symm u', equivF.symm v', fun h ↦ huv' (equivF.symm.injective h), fun F ↦ ?_⟩
  rw [edge_subset_facet_iff_dual hP h0 e F]
  change (equivF F).1 ⊆ e'.1 ↔ F = equivF.symm u' ∨ F = equivF.symm v'
  rw [hend' (equivF F), equivF.eq_symm_apply, equivF.eq_symm_apply]

/-- Translation preserves extreme points. -/
theorem mem_extremePoints_constVAdd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : E) {Q : Set E} {x : E} (hx : x ∈ Q.extremePoints ℝ) :
    q + x ∈ ((AffineEquiv.constVAdd ℝ E q) '' Q).extremePoints ℝ := by
  refine ⟨⟨x, hx.1, rfl⟩, fun a ha b hb hmix ↦ ?_⟩
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩ := hmix
  simp only [AffineEquiv.constVAdd_apply, vadd_eq_add] at hcomb
  have hcomb' : t₁ • a' + t₂ • b' = x := by
    have hq : t₁ • q + t₂ • q = q := by rw [← add_smul, hsum, one_smul]
    calc t₁ • a' + t₂ • b'
        = -q + ((t₁ • q + t₂ • q) + (t₁ • a' + t₂ • b')) := by simp [hq]
      _ = -q + (t₁ • (q + a') + t₂ • (q + b')) := by congr 1; module
      _ = -q + (q + x) := congrArg (-q + ·) hcomb
      _ = x := by simp
  have ha_eq : a' = x := hx.2 ha' hb' ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb'⟩
  have hb_eq : b' = x :=
    hx.2 hb' ha' ⟨t₂, t₁, ht₂, ht₁, by linarith, by rw [add_comm]; exact hcomb'⟩
  simp [ha_eq]

/-- Every extreme point of an origin-containing polytope of dimension at least `2` admits a unit
supporting vector in `vectorSpan ℝ Q₀`. -/
theorem exists_unit_normalCone_of_mem_extremePoints
    {Q₀ : Set (EuclideanSpace ℝ (Fin 3))} (hQ₀ : Convex.IsPolytope Q₀)
    (h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Q₀)
    (hdim : 2 ≤ Module.finrank ℝ (vectorSpan ℝ Q₀))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ Q₀.extremePoints ℝ) :
    ∃ u : vectorSpan ℝ Q₀, u ∈ Metric.sphere (0 : vectorSpan ℝ Q₀) 1 ∧
      (u : EuclideanSpace ℝ (Fin 3)) ∈ Convex.normalCone Q₀ {v} := by
  let W := vectorSpan ℝ Q₀
  have hQ₀_sub_W : ∀ x ∈ Q₀, x ∈ W := fun x hx ↦ by
    simpa using vsub_mem_vectorSpan ℝ hx h0_mem
  have hv_face : Convex.IsFace Q₀ {v} :=
    (hQ₀.isFace_iff_isExtreme (convex_singleton v)).mpr (isExtreme_singleton.mpr hv)
  obtain ⟨u₀, hu₀⟩ :=
    (Convex.isFace_iff_exists_supportFaceSet (K := Q₀) (singleton_nonempty v)).mp hv_face
  let uW : W := ⟨W.starProjection u₀, Submodule.starProjection_apply_mem W u₀⟩
  have hinner_eq : ∀ x ∈ Q₀, ⟪x, (uW : EuclideanSpace ℝ (Fin 3))⟫ = ⟪x, u₀⟫ := fun x hx ↦ by
    have hzero := sub_eq_zero.mp (by
      have h := Submodule.starProjection_inner_eq_zero u₀ x (hQ₀_sub_W x hx)
      rwa [inner_sub_left] at h)
    calc ⟪x, (uW : EuclideanSpace ℝ (Fin 3))⟫
        = ⟪(uW : EuclideanSpace ℝ (Fin 3)), x⟫ := real_inner_comm _ _
      _ = ⟪u₀, x⟫ := hzero.symm
      _ = ⟪x, u₀⟫ := real_inner_comm _ _
  have hsupp_uW : Convex.supportFaceSet Q₀ (uW : EuclideanSpace ℝ (Fin 3)) = {v} := by
    rw [hu₀]
    ext x
    simp only [Convex.mem_supportFaceSet_iff]
    exact and_congr_right fun hx ↦ ⟨fun h y hy ↦ by
      rw [← hinner_eq x hx, ← hinner_eq y hy]; exact h y hy,
      fun h y hy ↦ by rw [hinner_eq x hx, hinner_eq y hy]; exact h y hy⟩
  have huW_ne : uW ≠ 0 := by
    intro huW0
    rw [huW0] at hsupp_uW
    have hQ₀_sing : Q₀ = {v} := by
      rw [← hsupp_uW]
      ext x
      simp
    have hW0 : Module.finrank ℝ W = 0 := by
      rw [show W = vectorSpan ℝ ({v} : Set (EuclideanSpace ℝ (Fin 3))) from
        congrArg (vectorSpan ℝ) hQ₀_sing, vectorSpan_singleton, finrank_bot]
    dsimp [W] at hW0
    omega
  refine ⟨‖uW‖⁻¹ • uW,
    by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Subtype.coe_ne_coe.mpr huW_ne))], ?_⟩
  rw [Convex.mem_normalCone_iff, singleton_subset_iff]
  change v ∈ Convex.supportFaceSet Q₀ (‖uW‖⁻¹ • (uW : EuclideanSpace ℝ (Fin 3)))
  rw [Convex.mem_supportFaceSet_iff]
  refine ⟨extremePoints_subset hv, fun y hy ↦ ?_⟩
  have hv_mem : v ∈ Convex.supportFaceSet Q₀ (uW : EuclideanSpace ℝ (Fin 3)) :=
    hsupp_uW ▸ mem_singleton v
  have hle := (Convex.mem_supportFaceSet_iff.mp hv_mem).2 y hy
  rw [real_inner_smul_right, real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (norm_nonneg uW))

/-- Any two-coloring of the extreme points of a polytope of dimension at least `2` with both
colors nonempty admits a proper face containing extreme points of both colors. -/
theorem exists_proper_supportFaceSet_mem_both
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : Convex.IsPolytope Q)
    (hdim : 2 ≤ Module.finrank ℝ (vectorSpan ℝ Q))
    {A B : Set (EuclideanSpace ℝ (Fin 3))} (hcov : Q.extremePoints ℝ ⊆ A ∪ B)
    (hAne : (Q.extremePoints ℝ ∩ A).Nonempty) (hBne : (Q.extremePoints ℝ ∩ B).Nonempty) :
    ∃ G : Set (EuclideanSpace ℝ (Fin 3)),
      Convex.IsFace Q G ∧ G.Nonempty ∧ G ≠ Q ∧
        (G.extremePoints ℝ ∩ A).Nonempty ∧ (G.extremePoints ℝ ∩ B).Nonempty := by
  classical
  have hQne : Q.Nonempty := ⟨hAne.some, extremePoints_subset hAne.some_mem.1⟩
  obtain ⟨q₀, hq₀_int⟩ := hQne.intrinsicInterior hQ.convex
  let T : AffineEquiv ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (-q₀)
  let Q₀ : Set (EuclideanSpace ℝ (Fin 3)) := T '' Q
  have hQ₀_poly : Convex.IsPolytope Q₀ := hQ.image_affineEquiv T
  have h0Q₀ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ intrinsicInterior ℝ Q₀ := by
    rw [T.intrinsicInterior_image Q]
    exact ⟨q₀, hq₀_int, by simp [T, vadd_eq_add]⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Q₀ := intrinsicInterior_subset h0Q₀
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := vectorSpan ℝ Q₀
  have hW_dim : 2 ≤ Module.finrank ℝ W := by
    have hvs : vectorSpan ℝ Q₀ = vectorSpan ℝ Q := by
      dsimp only [Q₀, T]
      rw [vectorSpan_def, vectorSpan_def]
      congr 1
      ext z
      simp only [Set.mem_vsub, Set.mem_image, AffineEquiv.constVAdd_apply, vadd_eq_add,
        vsub_eq_sub]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a, ha, b, hb, by abel⟩
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨-q₀ + a, ⟨a, ha, rfl⟩, -q₀ + b, ⟨b, hb, rfl⟩, by abel⟩
    change 2 ≤ Module.finrank ℝ (vectorSpan ℝ Q₀)
    rw [hvs]
    exact hdim
  have hW_rank : 1 < Module.rank ℝ W := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (by omega : 1 < Module.finrank ℝ W)
  have hSph : IsConnected (Metric.sphere (0 : W) 1) :=
    isConnected_sphere hW_rank 0 zero_le_one
  have hQ₀_sub_W : ∀ x ∈ Q₀, x ∈ W := fun x hx ↦ by
    simpa using vsub_mem_vectorSpan ℝ hx h0_mem
  have haff_eq : affineSpan ℝ Q₀ = (W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) := by
    apply le_antisymm
    · rw [affineSpan_le]
      exact hQ₀_sub_W
    · intro x hx
      have hx' : x ∈ (W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) := hx
      rw [Submodule.mem_toAffineSubspace] at hx'
      simpa using AffineSubspace.vadd_mem_of_mem_direction
        (direction_affineSpan ℝ Q₀ ▸ hx') (subset_affineSpan ℝ Q₀ h0_mem)
  have hex_shift : ∀ {x : EuclideanSpace ℝ (Fin 3)},
      x ∈ Q.extremePoints ℝ → -q₀ + x ∈ Q₀.extremePoints ℝ := fun {x} hx ↦
    mem_extremePoints_constVAdd (-q₀) hx
  have hex_unshift : ∀ {y : EuclideanSpace ℝ (Fin 3)},
      y ∈ Q₀.extremePoints ℝ → q₀ + y ∈ Q.extremePoints ℝ := fun {y} hy ↦ by
    have h1 := mem_extremePoints_constVAdd q₀ hy
    have himg : (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) q₀) '' Q₀ = Q := by
      ext z
      simp only [Q₀, T, Set.mem_image, AffineEquiv.constVAdd_apply, vadd_eq_add]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ by simpa [← h] using ha,
        fun hz ↦ ⟨-q₀ + z, ⟨z, hz, rfl⟩, by abel⟩⟩
    rwa [himg] at h1
  let VA : Set (EuclideanSpace ℝ (Fin 3)) := {v ∈ Q₀.extremePoints ℝ | q₀ + v ∈ A}
  let VB : Set (EuclideanSpace ℝ (Fin 3)) := {v ∈ Q₀.extremePoints ℝ | q₀ + v ∈ B}
  let UA : Set W := ⋃ v ∈ VA, (Metric.sphere (0 : W) 1 ∩
    ((↑) : W → EuclideanSpace ℝ (Fin 3)) ⁻¹' Convex.normalCone Q₀ {v})
  let UB : Set W := ⋃ v ∈ VB, (Metric.sphere (0 : W) 1 ∩
    ((↑) : W → EuclideanSpace ℝ (Fin 3)) ⁻¹' Convex.normalCone Q₀ {v})
  have hVA_fin : VA.Finite := hQ₀_poly.extremePoints_finite.subset fun _ h ↦ h.1
  have hVB_fin : VB.Finite := hQ₀_poly.extremePoints_finite.subset fun _ h ↦ h.1
  have hUA_cl : IsClosed UA := hVA_fin.isClosed_biUnion fun v _ ↦
    Metric.isClosed_sphere.inter
      ((Convex.isClosed_normalCone Q₀ {v}).preimage continuous_subtype_val)
  have hUB_cl : IsClosed UB := hVB_fin.isClosed_biUnion fun v _ ↦
    Metric.isClosed_sphere.inter
      ((Convex.isClosed_normalCone Q₀ {v}).preimage continuous_subtype_val)
  have hUA_ne : (Metric.sphere (0 : W) 1 ∩ UA).Nonempty := by
    obtain ⟨x, hxQ, hxA⟩ := hAne
    obtain ⟨u, hu_sph, hu_nc⟩ :=
      exists_unit_normalCone_of_mem_extremePoints hQ₀_poly h0_mem hW_dim (hex_shift hxQ)
    refine ⟨u, hu_sph, mem_iUnion₂.mpr ⟨-q₀ + x, ⟨hex_shift hxQ, by simpa using hxA⟩,
      hu_sph, hu_nc⟩⟩
  have hUB_ne : (Metric.sphere (0 : W) 1 ∩ UB).Nonempty := by
    obtain ⟨x, hxQ, hxB⟩ := hBne
    obtain ⟨u, hu_sph, hu_nc⟩ :=
      exists_unit_normalCone_of_mem_extremePoints hQ₀_poly h0_mem hW_dim (hex_shift hxQ)
    refine ⟨u, hu_sph, mem_iUnion₂.mpr ⟨-q₀ + x, ⟨hex_shift hxQ, by simpa using hxB⟩,
      hu_sph, hu_nc⟩⟩
  have hcov_sph : Metric.sphere (0 : W) 1 ⊆ UA ∪ UB := by
    intro u hu_sph
    have hfin_ext : (Q₀.extremePoints ℝ).Finite := hQ₀_poly.extremePoints_finite
    have hne_ext : hfin_ext.toFinset.Nonempty := by
      obtain ⟨x, hxQ, _⟩ := hAne
      exact ⟨-q₀ + x, hfin_ext.mem_toFinset.mpr (hex_shift hxQ)⟩
    obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image hfin_ext.toFinset
      (fun z ↦ ⟪z, (u : EuclideanSpace ℝ (Fin 3))⟫) hne_ext
    have hv_ext : v ∈ Q₀.extremePoints ℝ := hfin_ext.mem_toFinset.mp hv_mem
    have hu_nc : (u : EuclideanSpace ℝ (Fin 3)) ∈ Convex.normalCone Q₀ {v} := by
      rw [Convex.mem_normalCone_iff, singleton_subset_iff, Convex.mem_supportFaceSet_iff]
      refine ⟨extremePoints_subset hv_ext, fun y hy ↦ ?_⟩
      rw [hQ₀_poly.convexHull_extremePoints] at hy
      have hsub : Q₀.extremePoints ℝ ⊆
          {z : EuclideanSpace ℝ (Fin 3) |
            ⟪z, (u : EuclideanSpace ℝ (Fin 3))⟫ ≤ ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫} :=
        fun z hz ↦ hv_max z (hfin_ext.mem_toFinset.mpr hz)
      have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin 3) |
          ⟪z, (u : EuclideanSpace ℝ (Fin 3))⟫ ≤ ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫} := by
        intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hx hy ⊢
        have h1 :
            a * ⟪x, (u : EuclideanSpace ℝ (Fin 3))⟫ ≤ a * ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫ :=
          mul_le_mul_of_nonneg_left hx ha
        have h2 :
            b * ⟪y, (u : EuclideanSpace ℝ (Fin 3))⟫ ≤ b * ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫ :=
          mul_le_mul_of_nonneg_left hy hb
        calc a * ⟪x, (u : EuclideanSpace ℝ (Fin 3))⟫ + b * ⟪y, (u : EuclideanSpace ℝ (Fin 3))⟫
            ≤ a * ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫ + b * ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫ :=
              add_le_add h1 h2
          _ = (a + b) * ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫ := by ring
          _ = ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫ := by rw [hab, one_mul]
      exact convexHull_min hsub hconv hy
    rcases hcov (hex_unshift hv_ext) with hA | hB
    · exact Or.inl (mem_iUnion₂.mpr ⟨v, ⟨hv_ext, hA⟩, hu_sph, hu_nc⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨v, ⟨hv_ext, hB⟩, hu_sph, hu_nc⟩)
  let UA' : Set W := Metric.sphere (0 : W) 1 ∩ UA
  let UB' : Set W := Metric.sphere (0 : W) 1 ∩ UB
  have hpre := (isPreconnected_iff_subset_of_fully_disjoint_closed Metric.isClosed_sphere).mp
    hSph.isPreconnected UA' UB' (Metric.isClosed_sphere.inter hUA_cl)
    (Metric.isClosed_sphere.inter hUB_cl) fun u hu ↦
      (hcov_sph hu).elim (fun h ↦ Or.inl ⟨hu, h⟩) (fun h ↦ Or.inr ⟨hu, h⟩)
  have hnot_disj : ¬ Disjoint UA' UB' := by
    intro hdisj
    rcases hpre hdisj with hsubA | hsubB
    · obtain ⟨u, hu_sph, huB⟩ := hUB_ne
      have hmem : u ∈ UA' ∩ UB' := ⟨hsubA hu_sph, ⟨hu_sph, huB⟩⟩
      rw [hdisj.inter_eq] at hmem
      exact hmem
    · obtain ⟨u, hu_sph, huA⟩ := hUA_ne
      have hmem : u ∈ UA' ∩ UB' := ⟨⟨hu_sph, huA⟩, hsubB hu_sph⟩
      rw [hdisj.inter_eq] at hmem
      exact hmem
  obtain ⟨u, ⟨hu_sph, huA⟩, ⟨-, huB⟩⟩ := Set.not_disjoint_iff.mp hnot_disj
  obtain ⟨vA, ⟨hvA_ext, hvA_in⟩, -, hu_ncA⟩ := mem_iUnion₂.mp huA
  obtain ⟨vB, ⟨hvB_ext, hvB_in⟩, -, hu_ncB⟩ := mem_iUnion₂.mp huB
  let G₀ : Set (EuclideanSpace ℝ (Fin 3)) :=
    Convex.supportFaceSet Q₀ (u : EuclideanSpace ℝ (Fin 3))
  have hG₀_face : Convex.IsFace Q₀ G₀ :=
    Convex.isFace_supportFaceSet Q₀ (u : EuclideanSpace ℝ (Fin 3))
  have hvA_G₀ : vA ∈ G₀ :=
    (Convex.mem_normalCone_iff.mp hu_ncA) (mem_singleton vA)
  have hvB_G₀ : vB ∈ G₀ :=
    (Convex.mem_normalCone_iff.mp hu_ncB) (mem_singleton vB)
  have hG₀_ne : G₀ ≠ Q₀ := by
    intro heq
    obtain ⟨-, hev⟩ := (TauCeti.mem_intrinsicInterior_iff_eventually (𝕜 := ℝ)).mp h0Q₀
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hev
    have hu_norm : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simpa using mem_sphere_zero_iff_norm.mp hu_sph
    have hy_ball : (δ / 2) • (u : EuclideanSpace ℝ (Fin 3)) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg (half_pos hδ_pos).le]
      exact half_lt_self hδ_pos
    have hy_aff : (δ / 2) • (u : EuclideanSpace ℝ (Fin 3)) ∈ affineSpan ℝ Q₀ := by
      rw [haff_eq]
      exact W.smul_mem (δ / 2) u.2
    have hy_Q₀ : (δ / 2) • (u : EuclideanSpace ℝ (Fin 3)) ∈ Q₀ := hδ_ball hy_ball hy_aff
    have h0_G₀ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ G₀ := heq ▸ h0_mem
    have hmax := (Convex.mem_supportFaceSet_iff.mp h0_G₀).2 _ hy_Q₀
    rw [inner_zero_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm] at hmax
    linarith
  let G : Set (EuclideanSpace ℝ (Fin 3)) := T.symm '' G₀
  have hG_face : Convex.IsFace Q G := by
    have h := hG₀_face.image_affineEquiv T.symm
    have himg' : T.symm '' Q₀ = Q := by
      rw [← Set.image_comp]
      simp
    rwa [himg'] at h
  have himgG : (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) q₀) '' G₀ = G := by
    ext z
    simp only [G, T, Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by simp [vadd_eq_add]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by simp [vadd_eq_add]⟩
  have hvA_Gext : q₀ + vA ∈ G.extremePoints ℝ := by
    have hmemA : vA ∈ G₀.extremePoints ℝ := hG₀_face.extremePoints_eq ▸ ⟨hvA_ext, hvA_G₀⟩
    exact himgG ▸ mem_extremePoints_constVAdd q₀ hmemA
  have hvB_Gext : q₀ + vB ∈ G.extremePoints ℝ := by
    have hmemB : vB ∈ G₀.extremePoints ℝ := hG₀_face.extremePoints_eq ▸ ⟨hvB_ext, hvB_G₀⟩
    exact himgG ▸ mem_extremePoints_constVAdd q₀ hmemB
  refine ⟨G, hG_face, ⟨q₀ + vA, extremePoints_subset hvA_Gext⟩, fun heq ↦ hG₀_ne ?_,
    ⟨q₀ + vA, hvA_Gext, hvA_in⟩, ⟨q₀ + vB, hvB_Gext, hvB_in⟩⟩
  ext z
  constructor <;> intro hz
  · have hzG : T.symm z ∈ G := ⟨z, hz, rfl⟩
    rw [heq] at hzG
    exact ⟨T.symm z, hzG, T.apply_symm_apply z⟩
  · obtain ⟨w, hw, rfl⟩ := hz
    have hwG : w ∈ G := heq ▸ hw
    obtain ⟨y, hy, rfl⟩ := hwG
    simpa using hy

private lemma reachable_in_facet {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (F : Face₂ P) {u v : Face₀ P} (hu : u.1 ⊆ F.1) (hv : v.1 ⊆ F.1) :
    (polytopeGraph hP).Reachable u v := by
  by_contra hnot
  let A : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x ∈ F.1.extremePoints ℝ | ∃ w : Face₀ P, w.pt = x ∧ (polytopeGraph hP).Reachable u w}
  let B : Set (EuclideanSpace ℝ (Fin 3)) := F.1.extremePoints ℝ \ A
  have hF_poly : Convex.IsPolytope F.1 := hP.of_isFace F.2.isFace
  have hF_dim2 : Module.finrank ℝ (vectorSpan ℝ F.1) = 2 :=
    ((isFacet_iff_finrank_two h0).mp F.2).2.2
  have hu_ext : u.pt ∈ F.1.extremePoints ℝ :=
    F.2.isFace.extremePoints_eq ▸ ⟨u.pt_mem_extremePoints hP, (Face₀.singleton_sub_iff u).mp hu⟩
  have hv_ext : v.pt ∈ F.1.extremePoints ℝ :=
    F.2.isFace.extremePoints_eq ▸ ⟨v.pt_mem_extremePoints hP, (Face₀.singleton_sub_iff v).mp hv⟩
  have huA : u.pt ∈ A := ⟨hu_ext, u, rfl, Graph.Reachable.refl trivial⟩
  have hvB : v.pt ∈ B := ⟨hv_ext, fun ⟨_, w, hwx, hr⟩ ↦
    hnot ((Face₀.pt_injective hwx) ▸ hr)⟩
  obtain ⟨G, hGF, hGne, hGF_ne, ⟨a, haG, haA⟩, ⟨b, hbG, hbB⟩⟩ :=
    exists_proper_supportFaceSet_mem_both hF_poly hF_dim2.ge
      (fun x hx ↦ by by_cases hxA : x ∈ A <;> [exact Or.inl hxA; exact Or.inr ⟨hx, hxA⟩])
      ⟨u.pt, hu_ext, huA⟩ ⟨v.pt, hv_ext, hvB⟩
  have hGP : Convex.IsFace P G := F.2.isFace.trans hP hGF
  have hab : a ≠ b := fun h ↦ hbB.2 (h ▸ haA)
  have hdim_lt : Module.finrank ℝ (vectorSpan ℝ G) < 2 := by
    have hlt := Convex.affineDim_lt_of_isFace_ne (F.2.isFace.convex hP.convex) hGF hGne hGF_ne
    rw [Convex.affineDim_def, Convex.affineDim_def] at hlt
    rw [hF_dim2] at hlt
    exact hlt
  have hdim_ge : 1 ≤ Module.finrank ℝ (vectorSpan ℝ G) := by
    by_contra h0dim
    have hsub : G.Subsingleton :=
      (Convex.affineDim_eq_zero_iff_subsingleton (P := G)).mp
        (by rw [Convex.affineDim_def]; omega)
    exact hab (hsub (extremePoints_subset haG) (extremePoints_subset hbG))
  have hdim_eq : Module.finrank ℝ (vectorSpan ℝ G) = 1 := by omega
  let e : Face₁ P := ⟨G, hGP, hGne, hdim_eq⟩
  obtain ⟨_, wA, hwA_pt, hrA⟩ := haA
  have haP : a ∈ P.extremePoints ℝ := (hGP.extremePoints_eq ▸ haG).1
  have hbP : b ∈ P.extremePoints ℝ := (hGP.extremePoints_eq ▸ hbG).1
  have hbF : b ∈ F.1.extremePoints ℝ := (hGF.extremePoints_eq ▸ hbG).1
  let wB : Face₀ P := (face₀EquivExtremePoints hP).symm ⟨b, hbP⟩
  have hwB_pt : wB.pt = b :=
    congrArg Subtype.val ((face₀EquivExtremePoints hP).apply_symm_apply ⟨b, hbP⟩)
  have hlink : (polytopeGraph hP).IsLink e wA wB :=
    ⟨fun h ↦ hab (hwA_pt ▸ hwB_pt ▸ congrArg Face₀.pt h),
      (Face₀.singleton_sub_iff wA).mpr (hwA_pt ▸ extremePoints_subset haG),
      (Face₀.singleton_sub_iff wB).mpr (hwB_pt ▸ extremePoints_subset hbG)⟩
  exact hbB.2 ⟨hbF, wB, hwB_pt, hrA.trans hlink.reachable⟩

/-- The `1`-skeleton multigraph of any origin-interior `3`-polytope is connected. -/
theorem connected_polytopeGraph {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P) :
    (polytopeGraph hP).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  have hPne : P.Nonempty := ⟨0, interior_subset h0⟩
  obtain ⟨v₀, hv₀⟩ : (P.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hPne.ne_empty (by rw [hP.convexHull_extremePoints, hemp, convexHull_empty])
  refine ⟨⟨(face₀EquivExtremePoints hP).symm ⟨v₀, hv₀⟩, trivial⟩, fun u v _ _ ↦ ?_⟩
  by_contra hnot
  let A : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x ∈ P.extremePoints ℝ | ∃ w : Face₀ P, w.pt = x ∧ (polytopeGraph hP).Reachable u w}
  let B : Set (EuclideanSpace ℝ (Fin 3)) := P.extremePoints ℝ \ A
  have huA : u.pt ∈ A := ⟨u.pt_mem_extremePoints hP, u, rfl, Graph.Reachable.refl trivial⟩
  have hvB : v.pt ∈ B := ⟨v.pt_mem_extremePoints hP, fun ⟨_, w, hwx, hr⟩ ↦
    hnot ((Face₀.pt_injective hwx) ▸ hr)⟩
  have hdimP : 2 ≤ Module.finrank ℝ (vectorSpan ℝ P) := by
    rw [finrank_vectorSpan_eq_three h0]; omega
  obtain ⟨G, hGP, hGne, hGP_ne, ⟨a, haG, haA⟩, ⟨b, hbG, hbB⟩⟩ :=
    exists_proper_supportFaceSet_mem_both hP hdimP
      (fun x hx ↦ by by_cases hxA : x ∈ A <;> [exact Or.inl hxA; exact Or.inr ⟨hx, hxA⟩])
      ⟨u.pt, u.pt_mem_extremePoints hP, huA⟩ ⟨v.pt, v.pt_mem_extremePoints hP, hvB⟩
  have hab : a ≠ b := fun h ↦ hbB.2 (h ▸ haA)
  have hdim_lt : Module.finrank ℝ (vectorSpan ℝ G) < 3 := by
    have hlt := Convex.affineDim_lt_of_isFace_ne hP.convex hGP hGne hGP_ne
    rw [Convex.affineDim_def, Convex.affineDim_def] at hlt
    rw [finrank_vectorSpan_eq_three h0] at hlt
    exact hlt
  have hdim_ge : 1 ≤ Module.finrank ℝ (vectorSpan ℝ G) := by
    by_contra h0dim
    have hsub : G.Subsingleton :=
      (Convex.affineDim_eq_zero_iff_subsingleton (P := G)).mp
        (by rw [Convex.affineDim_def]; omega)
    exact hab (hsub (extremePoints_subset haG) (extremePoints_subset hbG))
  obtain ⟨_, wA, hwA_pt, hrA⟩ := haA
  have hbP : b ∈ P.extremePoints ℝ := (hGP.extremePoints_eq ▸ hbG).1
  let wB : Face₀ P := (face₀EquivExtremePoints hP).symm ⟨b, hbP⟩
  have hwB_pt : wB.pt = b :=
    congrArg Subtype.val ((face₀EquivExtremePoints hP).apply_symm_apply ⟨b, hbP⟩)
  rcases Nat.lt_trichotomy (Module.finrank ℝ (vectorSpan ℝ G)) 2 with h1 | h2 | hgt
  · have hdim1 : Module.finrank ℝ (vectorSpan ℝ G) = 1 := by omega
    let e : Face₁ P := ⟨G, hGP, hGne, hdim1⟩
    have hlink : (polytopeGraph hP).IsLink e wA wB :=
      ⟨fun h ↦ hab (hwA_pt ▸ hwB_pt ▸ congrArg Face₀.pt h),
        (Face₀.singleton_sub_iff wA).mpr (hwA_pt ▸ extremePoints_subset haG),
        (Face₀.singleton_sub_iff wB).mpr (hwB_pt ▸ extremePoints_subset hbG)⟩
    exact hbB.2 ⟨hbP, wB, hwB_pt, hrA.trans hlink.reachable⟩
  · let F : Face₂ P := ⟨G, (isFacet_iff_finrank_two h0).mpr ⟨hGP, hGne, h2⟩⟩
    have hrAB : (polytopeGraph hP).Reachable wA wB := reachable_in_facet hP h0 F
      ((Face₀.singleton_sub_iff wA).mpr (hwA_pt ▸ extremePoints_subset haG))
      ((Face₀.singleton_sub_iff wB).mpr (hwB_pt ▸ extremePoints_subset hbG))
    exact hbB.2 ⟨hbP, wB, hwB_pt, hrA.trans hrAB⟩
  · omega

end OneSkeleton

/-! ### 3. Incidence matrix linear independence and rank on finite multigraphs -/

section IncidenceRank

open scoped Graph

/-- The kernel of the transposed oriented incidence matrix `(oK.incidenceMatrix ℝ)ᵀ` has
dimension equal to `K.componentCount`. -/
theorem finrank_ker_transpose_incidenceMatrix_eq_componentCount
    {α β : Type*} (K : Graph α β) [Fintype V(K)] (oK : K.Orientation) :
    Module.finrank ℝ (LinearMap.ker (oK.incidenceMatrix ℝ)ᵀ.mulVecLin) = K.componentCount := by
  classical
  let _ := Fintype.ofFinite K.ConnectedComponent
  let φ : (K.ConnectedComponent → ℝ) →ₗ[ℝ] (V(K) → ℝ) :=
    { toFun := fun g v ↦ g (K.connectedComponentOf v.1 v.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hφ_inj : Function.Injective φ := by
    intro g₁ g₂ h
    ext C
    obtain ⟨x, hxC⟩ := C.property.nonempty
    have hxK : x ∈ V(K) := C.property.le.vertexSet_mono hxC
    rw [C.eq_connectedComponentOf hxC]
    exact congr_fun h ⟨x, hxK⟩
  have hφ_range : LinearMap.range φ = LinearMap.ker (oK.incidenceMatrix ℝ)ᵀ.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      rw [LinearMap.mem_ker]
      ext e
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, oK.vecMul_incidenceMatrix_apply]
      dsimp [φ]
      rw [(K.connectedComponentOf_eq_connectedComponentOf_iff (oK.tail e).2 (oK.head e).2).mpr
        (oK.isLink e).reachable, sub_self]
    · intro f hf
      rw [LinearMap.mem_ker] at hf
      have hedge : ∀ e : E(K), f (oK.tail e) = f (oK.head e) := fun e ↦ by
        have h0 := congr_fun hf e
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, oK.vecMul_incidenceMatrix_apply] at h0
        exact sub_eq_zero.mp h0
      have hadj : ∀ {u v : α}, K.Adj u v → ∀ (hu : u ∈ V(K)) (hv : v ∈ V(K)),
          f ⟨u, hu⟩ = f ⟨v, hv⟩ := by
        rintro u v ⟨e, he⟩ hu hv
        let e' : E(K) := ⟨e, he.edge_mem⟩
        have h1 : ∀ x y (hx : x ∈ V(K)) (hy : y ∈ V(K)),
            x = (oK.tail e').1 → y = (oK.head e').1 → f ⟨x, hx⟩ = f ⟨y, hy⟩ := by
          rintro _ _ _ _ rfl rfl; exact hedge e'
        rcases he.eq_and_eq_or_eq_and_eq (oK.isLink e') with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
        · exact h1 u v hu hv hu_eq hv_eq
        · exact (h1 v u hv hu hv_eq hu_eq).symm
      have hwalk : ∀ {u v : α}, K.Walk u v → ∀ (hu : u ∈ V(K)) (hv : v ∈ V(K)),
          f ⟨u, hu⟩ = f ⟨v, hv⟩ := fun w ↦
        w.rec (motive := fun x y _ ↦ ∀ (hx : x ∈ V(K)) (hy : y ∈ V(K)),
          f ⟨x, hx⟩ = f ⟨y, hy⟩) (fun _ _ ↦ rfl) fun {x y z} _ hbc _ ih ha hc ↦
          (hadj hbc.adj ha hbc.right_mem).trans (ih hbc.right_mem hc)
      have hreach : ∀ {u v : α}, K.Reachable u v → ∀ (hu : u ∈ V(K)) (hv : v ∈ V(K)),
          f ⟨u, hu⟩ = f ⟨v, hv⟩ := fun hr hu hv ↦
        hr.elim fun w ↦ hwalk w hu hv
      refine ⟨fun C ↦ f ⟨C.property.nonempty.some,
        C.property.le.vertexSet_mono C.property.nonempty.some_mem⟩, ?_⟩
      ext v
      dsimp [φ]
      let C := K.connectedComponentOf v.1 v.2
      have hxr : K.Reachable v.1 C.property.nonempty.some :=
        (K.mem_vertexSet_connectedComponentOf_iff v.2).mp C.property.nonempty.some_mem
      exact (hreach hxr v.2 (C.property.le.vertexSet_mono C.property.nonempty.some_mem)).symm
  have heq := (LinearEquiv.ofInjective φ hφ_inj ≪≫ₗ LinearEquiv.ofEq _ _ hφ_range).finrank_eq
  rw [Module.finrank_pi] at heq
  rw [← heq, K.componentCount_def, Nat.card_eq_fintype_card]

private lemma rank_incidenceMatrix_add_cyclomaticNumber
    {α β : Type*} (K : Graph α β) [Fintype V(K)] [Fintype E(K)] (oK : K.Orientation) :
    Matrix.rank (oK.incidenceMatrix ℝ)ᵀ + K.cyclomaticNumber = Fintype.card E(K) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (oK.incidenceMatrix ℝ)ᵀ.mulVecLin
  have hrk : Module.finrank ℝ (LinearMap.range (oK.incidenceMatrix ℝ)ᵀ.mulVecLin) =
      Matrix.rank (oK.incidenceMatrix ℝ)ᵀ := rfl
  rw [hrk, Module.finrank_pi, finrank_ker_transpose_incidenceMatrix_eq_componentCount] at hrn
  have hcyc := K.ncard_vertexSet_add_cyclomaticNumber
  have hv_card : V(K).ncard = Fintype.card V(K) := Nat.card_eq_fintype_card
  have he_card : E(K).ncard = Fintype.card E(K) := Nat.card_eq_fintype_card
  rw [hv_card, he_card] at hcyc
  omega

/-- For any finite multigraph `G`, a subset `S : Set E(G)` has `ℝ`-linearly independent columns
in `o.incidenceMatrix ℝ` if and only if the edge-restricted subgraph is a forest. -/
theorem linearIndependent_cols_incidenceMatrix_iff
    {α β : Type*} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) (S : Set E(G)) :
    LinearIndepOn ℝ (o.incidenceMatrix ℝ).col S ↔ (G.restrict (Subtype.val '' S)).IsForest := by
  classical
  let instVG := Fintype.ofFinite V(G)
  let instEG := Fintype.ofFinite E(G)
  let H : Graph α β := G.restrict (Subtype.val '' S)
  have hH : H ≤ G := (G.restrict_isSpanningSubgraph (Subtype.val '' S)).le
  have hVH : Finite V(H) := by rw [Graph.vertexSet_restrict]; infer_instance
  have hEH : Finite E(H) := by
    rw [Graph.edgeSet_restrict]
    exact ((Set.Finite.image Subtype.val (Set.toFinite S)).inter_of_right E(G)).to_subtype
  let instVH := Fintype.ofFinite V(H)
  let instEH := Fintype.ofFinite E(H)
  have hcyc_forest : H.cyclomaticNumber = 0 ↔ H.IsForest :=
    H.cyclomaticNumber_eq_zero_iff_isForest
  have hrk := rank_incidenceMatrix_add_cyclomaticNumber H (o.restrict hH)
  rw [Matrix.rank_transpose] at hrk
  let eEquiv : S ≃ E(H) :=
    { toFun := fun e ↦ ⟨e.1.1, e.1.2, e.1, e.2, rfl⟩
      invFun := fun e ↦ ⟨⟨e.1, e.2.1⟩, by
        obtain ⟨x, hxS, hxe⟩ := e.2.2
        have hxeq : x = ⟨e.1, e.2.1⟩ := Subtype.ext hxe
        exact hxeq ▸ hxS⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hcol_eq : ∀ e : E(H),
      (o.incidenceMatrix ℝ).col (eEquiv.symm e).1 =
        ((o.restrict hH).incidenceMatrix ℝ).col e := fun e ↦ by
    ext v
    exact (o.incidenceMatrix_restrict_apply (R := ℝ) hH
      ⟨v.1, by rw [Graph.vertexSet_restrict]; exact v.2⟩ e).symm
  have hindep_iff : LinearIndepOn ℝ (o.incidenceMatrix ℝ).col S ↔
      LinearIndependent ℝ ((o.restrict hH).incidenceMatrix ℝ).col := by
    rw [LinearIndepOn, ← linearIndependent_equiv eEquiv.symm
      (f := fun e : S ↦ (o.incidenceMatrix ℝ).col e.1)]
    have hfun : ((fun e : S ↦ (o.incidenceMatrix ℝ).col e.1) ∘ eEquiv.symm) =
        ((o.restrict hH).incidenceMatrix ℝ).col := funext hcol_eq
    rw [hfun]
    exact Iff.rfl
  have hrank_iff : LinearIndependent ℝ ((o.restrict hH).incidenceMatrix ℝ).col ↔
      Matrix.rank ((o.restrict hH).incidenceMatrix ℝ) = Fintype.card E(H) := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (linearIndependent_iff_card_eq_finrank_span).trans eq_comm
  rw [hindep_iff, hrank_iff, ← hcyc_forest]
  omega

/-- On a connected finite multigraph `G`, the vertex–edge incidence matrix has rank `|V(G)| - 1`. -/
theorem rank_incidenceMatrix_of_connected
    {α β : Type*} (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    (hG : G.Connected) (o : G.Orientation) :
    Matrix.rank (o.incidenceMatrix ℝ) = Fintype.card V(G) - 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (o.incidenceMatrix ℝ)ᵀ.mulVecLin
  have hrk : Module.finrank ℝ (LinearMap.range (o.incidenceMatrix ℝ)ᵀ.mulVecLin) =
      Matrix.rank (o.incidenceMatrix ℝ) := by
    rw [← Matrix.rank_transpose]
    rfl
  rw [hrk, Module.finrank_pi, finrank_ker_transpose_incidenceMatrix_eq_componentCount,
    Graph.componentCount_eq_one_iff.mpr hG] at hrn
  omega

/-- On a connected finite multigraph `G`, the flow space `ker (o.incidenceMatrix ℝ)` has
dimension `|E(G)| - |V(G)| + 1`. -/
theorem finrank_ker_incidenceMatrix_of_connected
    {α β : Type*} (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    (hG : G.Connected) (o : G.Orientation) :
    Module.finrank ℝ (LinearMap.ker (o.incidenceMatrix ℝ).mulVecLin) =
      Fintype.card E(G) + 1 - Fintype.card V(G) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (o.incidenceMatrix ℝ).mulVecLin
  have hrk1 : Module.finrank ℝ (LinearMap.range (o.incidenceMatrix ℝ).mulVecLin) =
      Fintype.card V(G) - 1 := rank_incidenceMatrix_of_connected G hG o
  have hle : Module.finrank ℝ (LinearMap.range (o.incidenceMatrix ℝ).mulVecLin) ≤
      Fintype.card E(G) :=
    (o.incidenceMatrix ℝ).mulVecLin.finrank_range_le.trans_eq (Module.finrank_pi ℝ)
  rw [hrk1, Module.finrank_pi] at hrn
  rw [hrk1] at hle
  have hpos : 0 < Fintype.card V(G) :=
    Fintype.card_pos_iff.mpr ⟨⟨hG.nonempty.some, hG.nonempty.some_mem⟩⟩
  omega

end IncidenceRank

end Papers.arxiv_2409_15227
