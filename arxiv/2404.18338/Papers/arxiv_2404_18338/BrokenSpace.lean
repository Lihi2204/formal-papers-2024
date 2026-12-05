module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyao Xu, Dennis Gläser, "An extension of
   the box method discrete fracture model (Box-DFM) to include low-permeable barriers with
   minimal additional degrees of freedom", arXiv:2404.18338 (v1),
   https://arxiv.org/abs/2404.18338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18338.ExtendedNodes

/-!
# Broken `P¹`-Lagrange Finite Element Space and Canonical Nodal Isomorphism

Formalizes the broken `P¹`-Lagrange finite element space `brokenP1Submodule` on `Ω \ Γ` from
Xu and Gläser (`arXiv:2404.18338v1`, Section 3.2), proves topological continuity across vertices
outside `Γ` (`cornerNode_eq_of_vertex_mem_diff_barrierUnion`), establishes the canonical linear
isomorphism `brokenP1Equiv` between nodal vectors on `ExtendedNode` and `brokenP1Submodule`,
constructs the Lagrange basis `lagrangeBasisFun`, proves mesh-connectedness on `Ω \ Γ`
(`permeable_connected_of_isPreconnected`), and proves reduction to the conforming `P¹`-Lagrange
space when no barriers are present, entirely under standard Lean axioms.

## Main declarations

* `brokenP1Submodule`, `mem_brokenP1Submodule_iff`.
* `interior_closedInterior_subset_diff_barrierUnion`, `openSimplexFace_subset_diff_barrierUnion`,
  `cornerNode_eq_of_vertex_mem_diff_barrierUnion`, `cellAffine_eq_of_mem_closedInterior_inter`.
* `nodalEval`, `nodalEval_eq_zero_of_notMem`, `nodalEval_eq_cellAffine`,
  `nodalEval_mem_brokenP1Submodule`.
* `nodalToBrokenP1`, `nodalToBrokenP1_injective`, `nodalToBrokenP1_surjective`,
  `brokenP1Equiv`, `lagrangeBasisFun`, `eq_sum_smul_lagrangeBasisFun`,
  `linearIndependent_lagrangeBasisFun`.
* `MeshNonBarrierAdj`, `meshNonBarrier_connected_of_isPreconnected`.
* `indicator_mem_brokenP1Submodule_empty`, `mem_brokenP1Submodule_empty_iff`,
  `brokenP1Submodule_empty_piecewise_polyFun`.

## Source correspondence

* `main.tex` (`arXiv:2404.18338v1`): Section 3.1, Section 3.2, and Appendix A
  (`\label{app:SPD}`, connectedness of non-enclosed domains).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_18338

open FiniteElement Metric Set TopologicalSpace
open scoped RealInnerProductSpace Topology

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)
local notation "Tri2" => Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))

/-! ### Private Simplex Geometry Helpers -/

private lemma sum_fin3_eq_face_start_end {M : Type*} [AddCommMonoid M]
    (f : Fin 3) (g : Fin 3 → M) :
    ∑ k : Fin 3, g k = g f + g (startIdx f) + g (endIdx f) := by
  rw [Fin.sum_univ_three, startIdx_def, endIdx_def]; fin_cases f
  · rfl
  · change g 0 + g 1 + g 2 = g 1 + g 2 + g 0; ac_rfl
  · change g 0 + g 1 + g 2 = g 2 + g 0 + g 1; ac_rfl

private lemma apply_edgeParam (a : Vec2 →ᵃ[ℝ] ℝ) (T : Tri2) (f : Fin 3) (t : ℝ) :
    a (edgeParam T f t) = (1 - t) * a (edgeStart T f) + t * a (edgeEnd T f) := by
  rw [show edgeParam T f t = AffineMap.lineMap (edgeStart T f) (edgeEnd T f) t by
      rw [edgeParam_def, AffineMap.lineMap_apply_module],
    AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  simp [smul_eq_mul]

private lemma linearCombination_barycentricCoord (T : Tri2) (x : Vec2) :
    ∑ k : Fin 3, barycentricCoord T k x • T.points k = x := by
  have hx : Finset.univ.affineCombination ℝ T.points (fun k ↦ barycentricCoord T k x) = x := by
    simpa only [barycentricCoord_def, simplexAffineBasis_def] using
      (simplexAffineBasis T).affineCombination_coord_eq_self x
  rwa [Finset.affineCombination_eq_linear_combination _ _ _ (sum_barycentricCoord T x)] at hx

private lemma mem_interior_closedInterior_iff (T : Tri2) (x : Vec2) :
    x ∈ interior T.closedInterior ↔ ∀ k : Fin 3, 0 < barycentricCoord T k x := by
  rw [interior_closedInterior_eq_openPolyhedron, TauCeti.mem_openPolyhedron_iff]
  refine forall_congr' fun k ↦ ?_
  rw [barycentricCoord_apply_eq_norm_mul_sub,
    mul_pos_iff_of_pos_left (norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero T k)), sub_pos]

private lemma eq_vertex_of_barycentricCoord_eq_one (T : Tri2) {x : Vec2}
    (hx : x ∈ T.closedInterior) {k : Fin 3} (hk : barycentricCoord T k x = 1) :
    x = T.points k := by
  have hnn := (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx
  have hs := sum_barycentricCoord T x; rw [sum_fin3_eq_face_start_end k, hk] at hs
  have hlin := linearCombination_barycentricCoord T x
  rw [sum_fin3_eq_face_start_end k, hk,
    show barycentricCoord T (startIdx k) x = 0 by linarith [hnn (startIdx k), hnn (endIdx k)],
    show barycentricCoord T (endIdx k) x = 0 by linarith [hnn (startIdx k), hnn (endIdx k)]]
    at hlin
  simpa using hlin.symm

private lemma eq_edgeParam_of_barycentricCoord_zero (T : Tri2) (f : Fin 3) {x : Vec2}
    (hx : barycentricCoord T f x = 0) :
    x = edgeParam T f (barycentricCoord T (endIdx f) x) := by
  have hsum := sum_barycentricCoord T x
  rw [sum_fin3_eq_face_start_end f, hx, zero_add] at hsum
  have hlin := linearCombination_barycentricCoord T x
  rw [sum_fin3_eq_face_start_end f, hx, zero_smul, zero_add] at hlin
  rw [edgeParam_def, ← points_startIdx, ← points_endIdx,
    show 1 - barycentricCoord T (endIdx f) x =
      barycentricCoord T (startIdx f) x by linarith, hlin]

private lemma vertex_mem_closedInterior (T : Tri2) (k : Fin 3) : T.points k ∈ T.closedInterior :=
  (mem_closedInterior_iff_barycentricCoord_nonneg T _).mpr fun j ↦ by
    rw [barycentricCoord_apply_vertex]; split_ifs <;> norm_num

private lemma vertex_notMem_interior (T : Tri2) (k : Fin 3) :
    T.points k ∉ interior T.closedInterior := fun h ↦ by
  have hpos := (mem_interior_closedInterior_iff T (T.points k)).mp h (startIdx k)
  rw [barycentricCoord_apply_vertex,
    ite_eq_right_iff.mpr fun heq ↦ (startIdx_ne k heq).elim] at hpos
  exact lt_irrefl _ hpos

private lemma fin3_affineMap_sum_apply (f : Fin 3 → Vec2 →ᵃ[ℝ] ℝ) (x : Vec2) :
    (∑ k : Fin 3, f k) x = ∑ k : Fin 3, f k x := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]; rfl

private lemma affineMap_eq_sum_barycentricCoord (T : Tri2) (a : Vec2 →ᵃ[ℝ] ℝ) :
    a = ∑ k : Fin 3, a (T.points k) • barycentricCoord T k := by
  ext x; rw [fin3_affineMap_sum_apply]
  have hx : Finset.univ.affineCombination ℝ T.points (fun k ↦ barycentricCoord T k x) = x := by
    simpa only [barycentricCoord_def, simplexAffineBasis_def] using
      (simplexAffineBasis T).affineCombination_coord_eq_self x
  have hmap := Finset.univ.map_affineCombination T.points
    (fun k ↦ barycentricCoord T k x) (sum_barycentricCoord T x) a
  rw [hx, Finset.affineCombination_eq_linear_combination _ _ _ (sum_barycentricCoord T x)] at hmap
  simpa [Function.comp_apply, mul_comm] using hmap

/-! ### 1. Broken `P¹`-Lagrange Submodule and Canonical Nodal Isomorphism -/

section BrokenSubmodule

variable {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}

/-- Broken `P¹`-Lagrange finite element space of functions continuous on `Ω \ Γ`, zero outside
`Ω \ Γ`, and affine on each mesh triangle. -/
def brokenP1Submodule (Ω : Set Vec2) (mesh : Finset Tri2)
    (barriers : Finset (Tri2 × Fin 3)) : Submodule ℝ (Vec2 → ℝ) where
  carrier := { v | ContinuousOn v (Ω \ barrierUnion barriers) ∧
    (∀ x ∉ Ω \ barrierUnion barriers, v x = 0) ∧
    ∀ T ∈ mesh, ∃ a : Vec2 →ᵃ[ℝ] ℝ,
      Set.EqOn v a (T.closedInterior ∩ (Ω \ barrierUnion barriers)) }
  zero_mem' := ⟨continuousOn_const, fun _ _ ↦ rfl, fun _ _ ↦ ⟨0, fun _ _ ↦ rfl⟩⟩
  add_mem' := fun ⟨hc₁, hz₁, ha₁⟩ ⟨hc₂, hz₂, ha₂⟩ ↦
    ⟨hc₁.add hc₂, fun x hx ↦ by simp [hz₁ x hx, hz₂ x hx], fun T hT ↦
      let ⟨a₁, h₁⟩ := ha₁ T hT; let ⟨a₂, h₂⟩ := ha₂ T hT
      ⟨a₁ + a₂, fun x hx ↦ by simp [h₁ hx, h₂ hx]⟩⟩
  smul_mem' := fun c _ ⟨hc, hz, ha⟩ ↦
    ⟨continuousOn_const.mul hc, fun x hx ↦ by simp [hz x hx], fun T hT ↦
      let ⟨a, h⟩ := ha T hT; ⟨c • a, fun x hx ↦ by simp [h hx]⟩⟩

@[simp] theorem mem_brokenP1Submodule_iff {barriers : Finset (Tri2 × Fin 3)} {v : Vec2 → ℝ} :
    v ∈ brokenP1Submodule Ω mesh barriers ↔
      ContinuousOn v (Ω \ barrierUnion barriers) ∧ (∀ x ∉ Ω \ barrierUnion barriers, v x = 0) ∧
      ∀ T ∈ mesh, ∃ a : Vec2 →ᵃ[ℝ] ℝ,
        Set.EqOn v a (T.closedInterior ∩ (Ω \ barrierUnion barriers)) := by rfl

variable (hmesh : IsConformingMesh Ω mesh σ Q) (barriers : Finset (Tri2 × Fin 3))

private lemma eq_of_mem_interior_closedInterior (hmesh : IsConformingMesh Ω mesh σ Q)
    {T₁ T₂ : Tri2} (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh) {x : Vec2}
    (hx₁ : x ∈ interior T₁.closedInterior) (hx₂ : x ∈ T₂.closedInterior) : T₁ = T₂ := by
  by_contra hne
  rw [← closure_interior_closedInterior T₂, _root_.mem_closure_iff] at hx₂
  obtain ⟨y, hy₁, hy₂⟩ := hx₂ (interior T₁.closedInterior) isOpen_interior hx₁
  exact Set.disjoint_left.mp (hmesh.disjoint_interior hT₁ hT₂ hne) hy₁ hy₂

/-- Open interiors of mesh triangles lie inside `Ω \ barrierUnion barriers`. -/
theorem interior_closedInterior_subset_diff_barrierUnion (hbar : IsBarrierSet hmesh barriers)
    {T : Tri2} (hT : T ∈ mesh) : interior T.closedInterior ⊆ Ω \ barrierUnion barriers := by
  intro x hx; refine ⟨hmesh.interior_subset hT hx, fun hbarx ↦ ?_⟩
  obtain ⟨p, hp, hxp⟩ := mem_barrierUnion_iff.mp hbarx
  have heq := eq_of_mem_interior_closedInterior hmesh hT
    (mem_interiorMeshFacets_iff.mp (hbar.subset_interior hp)).1 hx hxp.1
  rw [heq] at hx; exact ((mem_interior_closedInterior_iff p.1 x).mp hx p.2).ne' hxp.2

private lemma triangle_mem_closedInterior_cases (T : Tri2) {x : Vec2}
    (hx : x ∈ T.closedInterior) : x ∈ interior T.closedInterior ∨
      (∃ f : Fin 3, x ∈ openSimplexFace T f) ∨ (∃ k : Fin 3, x = T.points k) := by
  have hnn := (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx
  by_cases hall : ∀ k : Fin 3, 0 < barycentricCoord T k x
  · exact Or.inl ((mem_interior_closedInterior_iff T x).mpr hall)
  · push Not at hall; obtain ⟨f, hf⟩ := hall
    have hf0 : barycentricCoord T f x = 0 := le_antisymm hf (hnn f)
    have hsum := sum_barycentricCoord T x
    rw [sum_fin3_eq_face_start_end f, hf0, zero_add] at hsum
    by_cases hs : 0 < barycentricCoord T (startIdx f) x <;>
      by_cases he : 0 < barycentricCoord T (endIdx f) x
    · refine Or.inr (Or.inl ⟨f, hf0, fun j hj ↦ ?_⟩)
      rcases fin3_eq_or_startIdx_or_endIdx f j with rfl | rfl | rfl
      · exact (hj rfl).elim
      · exact hs
      · exact he
    · have := le_antisymm (not_lt.mp he) (hnn _)
      exact Or.inr (Or.inr ⟨startIdx f, eq_vertex_of_barycentricCoord_eq_one T hx (by linarith)⟩)
    · have := le_antisymm (not_lt.mp hs) (hnn _)
      exact Or.inr (Or.inr ⟨endIdx f, eq_vertex_of_barycentricCoord_eq_one T hx (by linarith)⟩)
    · have h1 := le_antisymm (not_lt.mp hs) (hnn _)
      have h2 := le_antisymm (not_lt.mp he) (hnn _)
      linarith

private lemma eq_or_eq_partner_of_mem_openSimplexFace {p : Tri2 × Fin 3}
    (hp : p ∈ interiorMeshFacets Ω mesh) {x : Vec2} (hx : x ∈ openSimplexFace p.1 p.2)
    {S : Tri2} (hS : S ∈ mesh) (hxS : x ∈ S.closedInterior) :
    S = p.1 ∨ S = (hmesh.interiorPartner p).1 := by
  set q := hmesh.interiorPartner p; have hspec := hmesh.interiorPartner_spec hp
  have hxq : x ∈ openSimplexFace q.1 q.2 := (openSimplexFace_interiorPartner hmesh hp).symm ▸ hx
  have hcont : ∀ (T : Tri2) (f : Fin 3), x ∈ openSimplexFace T f →
      ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ j : Fin 3, j ≠ f → 0 < barycentricCoord T j y :=
    fun T f hxf ↦ by
      have hopen : IsOpen (⋂ (j : Fin 3) (_ : j ≠ f), {y | 0 < barycentricCoord T j y}) :=
        isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
          isOpen_lt continuous_const (barycentricCoord T j).continuous_of_finiteDimensional
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen x
        (by simp only [mem_iInter, mem_ofPred_eq]; exact hxf.2)
      exact ⟨δ, hδ, fun y hy j hj ↦ by
        have := hsub hy; simp only [mem_iInter, mem_ofPred_eq] at this; exact this j hj⟩
  obtain ⟨δ₁, hδ₁, hb₁⟩ := hcont p.1 p.2 hx; obtain ⟨δ₂, hδ₂, hb₂⟩ := hcont q.1 q.2 hxq
  set δ := min δ₁ δ₂; set n := simplexOutwardNormal p.1 p.2
  have hn1 : ‖n‖ = 1 := norm_simplexOutwardNormal p.1 p.2
  have hthr : ∀ (T : Tri2) (f : Fin 3), barycentricCoord T f x = 0 →
      ⟪x, simplexOutwardNormal T f⟫ = simplexFacetThreshold T f := fun T f h0 ↦ by
    have h := barycentricCoord_apply_eq_norm_mul_sub T f x
    rw [h0, eq_comm, mul_eq_zero,
      or_iff_right (norm_ne_zero_iff.mpr (affineGrad_barycentricCoord_ne_zero T f)),
      sub_eq_zero] at h; exact h.symm
  by_contra hnot; push Not at hnot
  rw [← closure_interior_closedInterior S, _root_.mem_closure_iff] at hxS
  obtain ⟨z, hz_ball, hz_int⟩ := hxS (Metric.ball x δ) Metric.isOpen_ball
    (Metric.mem_ball_self (lt_min hδ₁ hδ₂))
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.inter isOpen_interior) z
    ⟨hz_ball, hz_int⟩
  have hpick : ∃ y ∈ Metric.ball x δ ∩ interior S.closedInterior, ⟪y, n⟫ ≠ ⟪x, n⟫ := by
    by_cases hzn : ⟪z, n⟫ = ⟪x, n⟫
    · refine ⟨z + (ε / 2) • n, hεsub ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn1, mul_one,
          Real.norm_of_nonneg (half_pos hε).le]; linarith
      · rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn1, hzn]; linarith
    · exact ⟨z, ⟨hz_ball, hz_int⟩, hzn⟩
  obtain ⟨y, ⟨hy_ball, hy_int⟩, hyn⟩ := hpick
  rcases lt_or_gt_of_ne hyn with hlt | hgt
  · refine Set.disjoint_left.mp (hmesh.disjoint_interior hS
      (mem_interiorMeshFacets_iff.mp hp).1 hnot.1) hy_int
      ((mem_interior_closedInterior_iff _ _).mpr fun j ↦
        if hj : j = p.2 then ?_
        else hb₁ y (Metric.ball_subset_ball (min_le_left _ _) hy_ball) j hj)
    subst hj; rw [barycentricCoord_apply_eq_norm_mul_sub]
    exact mul_pos (norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero _ _))
      (sub_pos.mpr (hthr p.1 p.2 hx.1 ▸ hlt))
  · refine Set.disjoint_left.mp (hmesh.disjoint_interior hS
      (mem_interiorMeshFacets_iff.mp hspec.1).1 hnot.2) hy_int
      ((mem_interior_closedInterior_iff _ _).mpr fun j ↦
        if hj : j = q.2 then ?_ else
          hb₂ y (Metric.ball_subset_ball (min_le_right _ _) hy_ball) j hj)
    subst hj; rw [barycentricCoord_apply_eq_norm_mul_sub]
    have hqthr := hthr q.1 q.2 hxq.1; rw [hspec.2.2] at hqthr ⊢
    exact mul_pos (norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero _ _))
      (sub_pos.mpr (by rw [← hqthr, inner_neg_right, inner_neg_right]; linarith))

/-- Two interior mesh facets sharing the same closed geometric edge are either identical or
interior partners of each other. -/
theorem eq_or_eq_partner_of_simplexFace_eq {p r : Tri2 × Fin 3}
    (hp : p ∈ interiorMeshFacets Ω mesh) (hr : r ∈ interiorMeshFacets Ω mesh)
    (hface : simplexFace r.1 r.2 = simplexFace p.1 p.2) :
    r = p ∨ r = hmesh.interiorPartner p := by
  set x := edgeParam p.1 p.2 (1 / 2)
  have hx_open : x ∈ openSimplexFace p.1 p.2 := by
    rw [openSimplexFace_eq_openSegment, openSegment_eq_image]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, (edgeParam_def _ _ _).symm⟩
  have hx_face : x ∈ simplexFace p.1 p.2 := by
    rw [simplexFace_eq_segment, segment_eq_image]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, (edgeParam_def _ _ _).symm⟩
  have hxr : x ∈ simplexFace r.1 r.2 := hface.symm ▸ hx_face
  have hr_mesh : r.1 ∈ mesh := (mem_interiorMeshFacets_iff.mp hr).1
  rcases eq_or_eq_partner_of_mem_openSimplexFace hmesh hp hx_open hr_mesh hxr.1 with heq | heq
  · have hf : r.2 = p.2 := by_contra fun hne ↦ (hx_open.2 r.2 hne).ne' (heq ▸ hxr.2)
    exact Or.inl (Prod.ext heq hf)
  · have hxq : x ∈ openSimplexFace (hmesh.interiorPartner p).1 (hmesh.interiorPartner p).2 :=
      (openSimplexFace_interiorPartner hmesh hp).symm ▸ hx_open
    have hf : r.2 = (hmesh.interiorPartner p).2 :=
      by_contra fun hne ↦ (hxq.2 r.2 hne).ne' (heq ▸ hxr.2)
    exact Or.inr (Prod.ext heq hf)

/-- Every non-barrier interior open facet is contained in `Ω \ barrierUnion barriers`. -/
theorem openSimplexFace_subset_diff_barrierUnion (hbar : IsBarrierSet hmesh barriers)
    {p : Tri2 × Fin 3} (hp : p ∈ interiorMeshFacets Ω mesh) (hnb : p ∉ barriers) :
    openSimplexFace p.1 p.2 ⊆ Ω \ barrierUnion barriers := by
  intro x hx; have hp_mem := mem_interiorMeshFacets_iff.mp hp
  refine ⟨(hmesh.facet_dichotomy hp_mem.1 p.2).resolve_left hp_mem.2 |>.1 hx, fun hbarx ↦ ?_⟩
  obtain ⟨r, hr, hxr⟩ := mem_barrierUnion_iff.mp hbarx
  have hr_mesh := (mem_interiorMeshFacets_iff.mp (hbar.subset_interior hr)).1
  rcases eq_or_eq_partner_of_mem_openSimplexFace hmesh hp hx hr_mesh hxr.1 with heq | heq
  · have hf : r.2 = p.2 := by_contra fun hne ↦ (hx.2 r.2 hne).ne' (heq ▸ hxr.2)
    exact hnb (show p ∈ barriers by rwa [show p = r from Prod.ext heq.symm hf.symm])
  · have hxq : x ∈ openSimplexFace (hmesh.interiorPartner p).1 (hmesh.interiorPartner p).2 :=
      (openSimplexFace_interiorPartner hmesh hp).symm ▸ hx
    have hf : r.2 = (hmesh.interiorPartner p).2 :=
      by_contra fun hne ↦ (hxq.2 r.2 hne).ne' (heq ▸ hxr.2)
    exact hnb ((hbar.partner_mem_iff hp).mp
      (show hmesh.interiorPartner p ∈ barriers by
        rwa [show _ = r from Prod.ext heq.symm hf.symm]))

private lemma isPreconnected_ball_diff_singleton (x : Vec2) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball x r \ {x}) := by
  set U₁ := Metric.ball x r ∩ {y : Vec2 | x.ofLp 0 < y.ofLp 0}
  set U₂ := Metric.ball x r ∩ {y : Vec2 | y.ofLp 0 < x.ofLp 0}
  set U₃ := Metric.ball x r ∩ {y : Vec2 | x.ofLp 1 < y.ofLp 1}
  set U₄ := Metric.ball x r ∩ {y : Vec2 | y.ofLp 1 < x.ofLp 1}
  have hpt : ∀ (s₀ s₁ : ℝ), |s₀| = r / 4 → |s₁| = r / 4 →
      x + WithLp.toLp 2 ![s₀, s₁] ∈ Metric.ball x r := fun s₀ s₁ h0 h1 ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, h0, h1]
    exact (Real.sqrt_lt' hr).mpr (by nlinarith)
  have hr4 : |r / 4| = r / 4 := abs_of_pos (by linarith)
  have hnr4 : |-(r / 4)| = r / 4 := by rw [abs_neg, hr4]
  have h13 : (U₁ ∩ U₃).Nonempty := ⟨x + WithLp.toLp 2 ![r / 4, r / 4],
    ⟨hpt _ _ hr4 hr4, by simp; linarith⟩, ⟨hpt _ _ hr4 hr4, by simp; linarith⟩⟩
  have h132 : ((U₁ ∪ U₃) ∩ U₂).Nonempty := ⟨x + WithLp.toLp 2 ![-(r / 4), r / 4],
    Or.inr ⟨hpt _ _ hnr4 hr4, by simp; linarith⟩, ⟨hpt _ _ hnr4 hr4, by simp; linarith⟩⟩
  have h1324 : (((U₁ ∪ U₃) ∪ U₂) ∩ U₄).Nonempty := ⟨x + WithLp.toLp 2 ![-(r / 4), -(r / 4)],
    Or.inr ⟨hpt _ _ hnr4 hnr4, by simp; linarith⟩, ⟨hpt _ _ hnr4 hnr4, by simp; linarith⟩⟩
  have heq : ((U₁ ∪ U₃) ∪ U₂) ∪ U₄ = Metric.ball x r \ {x} := by
    ext y; simp only [U₁, U₂, U₃, U₄, mem_union, mem_inter_iff, mem_ofPred_eq, mem_sdiff,
      mem_singleton_iff]
    refine ⟨by rintro (((⟨hy, h⟩ | ⟨hy, h⟩) | ⟨hy, h⟩) | ⟨hy, h⟩) <;>
      exact ⟨hy, fun heq ↦ by subst heq; linarith⟩, fun ⟨hy, hne⟩ ↦ ?_⟩
    by_cases h0 : y.ofLp 0 = x.ofLp 0
    · have h1 : y.ofLp 1 ≠ x.ofLp 1 := fun h1 ↦ hne (by ext i; fin_cases i <;> assumption)
      rcases lt_or_gt_of_ne h1 with h | h
      · exact Or.inr ⟨hy, h⟩
      · exact Or.inl (Or.inl (Or.inr ⟨hy, h⟩))
    · rcases lt_or_gt_of_ne h0 with h | h
      · exact Or.inl (Or.inr ⟨hy, h⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨hy, h⟩))
  rw [← heq]
  have hconv : ∀ (i : Fin 2) (c : ℝ),
      IsPreconnected (Metric.ball x r ∩ {y : Vec2 | c < y.ofLp i}) ∧
      IsPreconnected (Metric.ball x r ∩ {y : Vec2 | y.ofLp i < c}) := fun i c ↦
    ⟨((convex_ball x r).inter (convex_halfSpace_gt
        (EuclideanSpace.proj i).isLinear c)).isPreconnected,
     ((convex_ball x r).inter (convex_halfSpace_lt
        (EuclideanSpace.proj i).isLinear c)).isPreconnected⟩
  exact (((((hconv 0 _).1.union' h13 (hconv 1 _).1).union' h132 (hconv 0 _).2).union'
    h1324 (hconv 1 _).2))

private lemma vertex_of_mem_closedInterior_at_vertex (hmesh : IsConformingMesh Ω mesh σ Q)
    {T₁ S : Tri2} (hT₁ : T₁ ∈ mesh) (hS : S ∈ mesh) {k₁ : Fin 3}
    (hxΩ : T₁.points k₁ ∈ Ω) (hxS : T₁.points k₁ ∈ S.closedInterior) :
    ∃ k : Fin 3, S.points k = T₁.points k₁ := by
  rcases triangle_mem_closedInterior_cases S hxS with hint | ⟨f, hof⟩ | ⟨k, hk⟩
  · have heq := eq_of_mem_interior_closedInterior hmesh hS hT₁ hint
      (vertex_mem_closedInterior T₁ k₁)
    subst heq; exact (vertex_notMem_interior S k₁ hint).elim
  · have hpf : (S, f) ∈ interiorMeshFacets Ω mesh := mem_interiorMeshFacets_iff.mpr ⟨hS, fun hfr ↦
      (hmesh.isOpen.frontier_eq ▸ hfr ⟨hxS, hof.1⟩).2 hxΩ⟩
    have hofT₁ : ∃ f₁ : Fin 3, T₁.points k₁ ∈ openSimplexFace T₁ f₁ := by
      rcases eq_or_eq_partner_of_mem_openSimplexFace hmesh hpf hof hT₁
          (vertex_mem_closedInterior T₁ k₁) with rfl | heq
      · exact ⟨f, hof⟩
      · have hof' : T₁.points k₁ ∈ openSimplexFace (hmesh.interiorPartner (S, f)).1
            (hmesh.interiorPartner (S, f)).2 :=
          (openSimplexFace_interiorPartner hmesh hpf).symm ▸ hof
        exact ⟨(hmesh.interiorPartner (S, f)).2, by rw [← heq] at hof'; exact hof'⟩
    obtain ⟨f₁, hf₁⟩ := hofT₁
    rcases fin3_eq_or_startIdx_or_endIdx f₁ k₁ with rfl | rfl | rfl
    · have := hf₁.1; rw [barycentricCoord_apply_vertex] at this; simp at this
    · have hpos := hf₁.2 (endIdx f₁) (endIdx_ne f₁)
      rw [barycentricCoord_apply_vertex,
        ite_eq_right_iff.mpr fun h ↦ (startIdx_ne_endIdx f₁ h.symm).elim] at hpos
      exact (lt_irrefl _ hpos).elim
    · have hpos := hf₁.2 (startIdx f₁) (startIdx_ne f₁)
      rw [barycentricCoord_apply_vertex,
        ite_eq_right_iff.mpr fun h ↦ (startIdx_ne_endIdx f₁ h).elim] at hpos
      exact (lt_irrefl _ hpos).elim
  · exact ⟨k, hk.symm⟩

/-- Corners sharing a vertex in `Ω \ barrierUnion barriers` lie in the same extended node. -/
theorem cornerNode_eq_of_vertex_mem_diff_barrierUnion {T₁ T₂ : Tri2} (hT₁ : T₁ ∈ mesh)
    (hT₂ : T₂ ∈ mesh) {k₁ k₂ : Fin 3} (hpt : T₁.points k₁ = T₂.points k₂)
    (hx : T₁.points k₁ ∈ Ω \ barrierUnion barriers) :
    cornerNode hmesh barriers ⟨(T₁, k₁), hT₁⟩ = cornerNode hmesh barriers ⟨(T₂, k₂), hT₂⟩ := by
  by_contra hne
  have : Finite (MeshCorner mesh) := finite_meshCorner mesh
  set x := T₁.points k₁; set i₁ := cornerNode hmesh barriers ⟨(T₁, k₁), hT₁⟩
  set BadT : Set Vec2 := ⋃ S ∈ mesh, ⋃ (_ : x ∉ S.closedInterior), S.closedInterior
  set BadF : Set Vec2 := ⋃ S ∈ mesh, ⋃ (f : Fin 3), ⋃ (_ : x ∉ simplexFace S f), simplexFace S f
  have hBadT : IsClosed BadT := isClosed_biUnion_finset fun S _ ↦
    isClosed_iUnion_of_finite fun _ ↦ isClosed_closedInterior S
  have hBadF : IsClosed BadF := isClosed_biUnion_finset fun S _ ↦
    isClosed_iUnion_of_finite fun _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_simplexFace S _
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    ((isOpen_diff_barrierUnion hmesh barriers).inter (hBadT.union hBadF).isOpen_compl) x
    ⟨hx, fun h ↦ h.elim
      (by simp only [BadT, mem_iUnion, exists_prop]; tauto)
      (by simp only [BadF, mem_iUnion, exists_prop]; tauto)⟩
  set A : Set Vec2 := ⋃ c : MeshCorner mesh,
    ⋃ (_ : c.1.1.points c.1.2 = x ∧ cornerNode hmesh barriers c = i₁), c.1.1.closedInterior
  set B : Set Vec2 := ⋃ c : MeshCorner mesh,
    ⋃ (_ : c.1.1.points c.1.2 = x ∧ cornerNode hmesh barriers c ≠ i₁), c.1.1.closedInterior
  have hA : IsClosed A := isClosed_iUnion_of_finite fun c ↦
    isClosed_iUnion_of_finite fun _ ↦ isClosed_closedInterior c.1.1
  have hB : IsClosed B := isClosed_iUnion_of_finite fun c ↦
    isClosed_iUnion_of_finite fun _ ↦ isClosed_closedInterior c.1.1
  have hcov : Metric.ball x r \ {x} ⊆ A ∪ B := by
    intro y ⟨hy_ball, _⟩; have hyU := hball hy_ball
    obtain ⟨S, hS, hyS⟩ := mem_iUnion₂.mp
      (hmesh.iUnion_closedInterior.symm ▸ subset_closure hyU.1.1)
    have hxS : x ∈ S.closedInterior := by_contra fun hn ↦
      hyU.2 (Or.inl (mem_iUnion₂.mpr ⟨S, hS, mem_iUnion.mpr ⟨hn, hyS⟩⟩))
    obtain ⟨k, hk⟩ := vertex_of_mem_closedInterior_at_vertex hmesh hT₁ hS hx.1 hxS
    by_cases heq : cornerNode hmesh barriers ⟨(S, k), hS⟩ = i₁
    · exact Or.inl (mem_iUnion.mpr ⟨⟨(S, k), hS⟩, mem_iUnion.mpr ⟨⟨hk, heq⟩, hyS⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨(S, k), hS⟩, mem_iUnion.mpr ⟨⟨hk, heq⟩, hyS⟩⟩)
  have hdisj : (Metric.ball x r \ {x}) ∩ (A ∩ B) = ∅ := by
    ext y; simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨hy_ball, hyx⟩, hyA, hyB⟩; have hyU := hball hy_ball
    simp only [A, B, mem_iUnion, exists_prop] at hyA hyB
    obtain ⟨c₁, ⟨hj₁, hn₁⟩, hyS₁⟩ := hyA; obtain ⟨c₂, ⟨hj₂, hn₂⟩, hyS₂⟩ := hyB
    have hS12 : c₁.1.1 ≠ c₂.1.1 := fun heq ↦ hn₂ ((congrArg (cornerNode hmesh barriers)
      (Subtype.ext (Prod.ext heq (c₂.1.1.independent.injective
        ((heq ▸ hj₁).trans hj₂.symm))))).symm.trans hn₁)
    have hxnf : ∀ (f : Fin 3), c₁.1.1.points f = x → x ∉ simplexFace c₁.1.1 f := fun f hf hxf ↦ by
      have h0 := (mem_simplexFace_iff.mp hxf).2; rw [← hf, barycentricCoord_apply_vertex] at h0
      simp at h0
    rcases triangle_mem_closedInterior_cases c₁.1.1 hyS₁ with hint | ⟨f₁, hof₁⟩ | ⟨m, hm⟩
    · exact hS12 (eq_of_mem_interior_closedInterior hmesh c₁.2 c₂.2 hint hyS₂)
    · have hf₁_ne : f₁ ≠ c₁.1.2 := fun heq ↦ hyU.2 (Or.inr (mem_iUnion₂.mpr ⟨c₁.1.1, c₁.2,
        mem_iUnion.mpr ⟨f₁, mem_iUnion.mpr ⟨hxnf f₁ (heq ▸ hj₁), ⟨hyS₁, hof₁.1⟩⟩⟩⟩))
      have hpf : (c₁.1.1, f₁) ∈ interiorMeshFacets Ω mesh := mem_interiorMeshFacets_iff.mpr
        ⟨c₁.2, fun hfr ↦ (hmesh.isOpen.frontier_eq ▸ hfr ⟨hyS₁, hof₁.1⟩).2 hyU.1.1⟩
      have hnb : (c₁.1.1, f₁) ∉ barriers := fun hmem ↦
        hyU.1.2 (mem_barrierUnion_iff.mpr ⟨(c₁.1.1, f₁), hmem, ⟨hyS₁, hof₁.1⟩⟩)
      have hpart := (eq_or_eq_partner_of_mem_openSimplexFace
        hmesh hpf hof₁ c₂.2 hyS₂).resolve_left hS12.symm
      exact hn₂ ((cornerNode_eq_of_directAdj hmesh barriers
        ((directNonBarrierAdj_iff hmesh barriers _ _).mpr
          ⟨hj₁.trans hj₂.symm, f₁, hf₁_ne, hpf, hnb, hpart.symm⟩)).symm.trans hn₁)
    · by_cases hmj : m = c₁.1.2
      · exact hyx (hm.trans (hmj ▸ hj₁))
      · exact hyU.2 (Or.inr (mem_iUnion₂.mpr ⟨c₁.1.1, c₁.2, mem_iUnion.mpr ⟨c₁.1.2, mem_iUnion.mpr
          ⟨hxnf c₁.1.2 hj₁, mem_simplexFace_iff.mpr ⟨hyS₁, by
            rw [hm, barycentricCoord_apply_vertex,
              ite_eq_right_iff.mpr fun h ↦ (hmj h.symm).elim]⟩⟩⟩⟩))
  have hpt_in : ∀ (T : Tri2) (k : Fin 3), T.points k = x →
      ∃ y ∈ Metric.ball x r \ {x}, y ∈ T.closedInterior := fun T k hk ↦ by
    obtain ⟨z, hz⟩ := nonempty_interior_closedInterior T
    have hzx : z ≠ x := fun heq ↦ vertex_notMem_interior T k (hk.symm ▸ heq ▸ hz)
    have hnorm : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
    set t := min (1 / 2) (r / (2 * ‖z - x‖))
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨(1 - t) • x + t • z, ⟨?_, fun heq ↦ ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show (1 - t) • x + t • z - x = t • (z - x) by module,
        norm_smul, Real.norm_of_nonneg ht0.le]
      calc t * ‖z - x‖ ≤ r / (2 * ‖z - x‖) * ‖z - x‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm.le
        _ = r / 2 := by field_simp [hnorm.ne']
        _ < r := half_lt_self hr
    · have hsub : t • (z - x) = 0 := by
        rw [← show (1 - t) • x + t • z - x = t • (z - x) by module, heq, sub_self]
      rcases smul_eq_zero.mp hsub with h | h <;> [linarith; exact hzx (sub_eq_zero.mp h)]
    · rw [mem_closedInterior_iff_barycentricCoord_nonneg]; intro j
      rw [show (1 - t) • x + t • z = AffineMap.lineMap x z t by
          rw [AffineMap.lineMap_apply_module],
        AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      simp only [smul_eq_mul]
      have hxj := (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp
        (hk ▸ vertex_mem_closedInterior T k) j
      have hzj := ((mem_interior_closedInterior_iff T z).mp hz j).le
      nlinarith
  obtain ⟨y₁, hy₁_b, hy₁T⟩ := hpt_in T₁ k₁ rfl; obtain ⟨y₂, hy₂_b, hy₂T⟩ := hpt_in T₂ k₂ hpt.symm
  have hy₁A : y₁ ∈ A := mem_iUnion.mpr ⟨⟨(T₁, k₁), hT₁⟩, mem_iUnion.mpr ⟨⟨rfl, rfl⟩, hy₁T⟩⟩
  have hy₂B : y₂ ∈ B := mem_iUnion.mpr
    ⟨⟨(T₂, k₂), hT₂⟩, mem_iUnion.mpr ⟨⟨hpt.symm, Ne.symm hne⟩, hy₂T⟩⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp (isPreconnected_ball_diff_singleton x hr)
      A B hA hB hcov hdisj with hsubA | hsubB
  · exact Set.eq_empty_iff_forall_notMem.mp hdisj y₂ ⟨hy₂_b, hsubA hy₂_b, hy₂B⟩
  · exact Set.eq_empty_iff_forall_notMem.mp hdisj y₁ ⟨hy₁_b, hy₁A, hsubB hy₁_b⟩

/-- Consistency theorem: on `Ω \ barrierUnion barriers`, `cellAffine` is independent of the
containing mesh triangle. -/
theorem cellAffine_eq_of_mem_closedInterior_inter (u : ExtendedNode hmesh barriers → ℝ)
    {T₁ T₂ : Tri2} (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh) {x : Vec2}
    (hx : x ∈ Ω \ barrierUnion barriers) (hx₁ : x ∈ T₁.closedInterior)
    (hx₂ : x ∈ T₂.closedInterior) :
    cellAffine hmesh barriers u T₁ hT₁ x = cellAffine hmesh barriers u T₂ hT₂ x := by
  rcases triangle_mem_closedInterior_cases T₁ hx₁ with hint | ⟨f₁, hof₁⟩ | ⟨k₁, rfl⟩
  · have heq := eq_of_mem_interior_closedInterior hmesh hT₁ hT₂ hint hx₂; subst heq; rfl
  · have hpf : (T₁, f₁) ∈ interiorMeshFacets Ω mesh := mem_interiorMeshFacets_iff.mpr
      ⟨hT₁, fun hfr ↦ (hmesh.isOpen.frontier_eq ▸ hfr ⟨hx₁, hof₁.1⟩).2 hx.1⟩
    have hnb : (T₁, f₁) ∉ barriers := fun hmem ↦
      hx.2 (mem_barrierUnion_iff.mpr ⟨(T₁, f₁), hmem, ⟨hx₁, hof₁.1⟩⟩)
    rcases eq_or_eq_partner_of_mem_openSimplexFace hmesh hpf hof₁ hT₂ hx₂ with rfl | hpart
    · rfl
    · subst hpart
      set t := barycentricCoord T₁ (endIdx f₁) x
      rw [eq_edgeParam_of_barycentricCoord_zero T₁ f₁ hof₁.1, cellAffine_edgeParam, apply_edgeParam]
      have hstart : cellAffine hmesh barriers u (hmesh.interiorPartner (T₁, f₁)).1 hT₂
          (edgeStart T₁ f₁) = u (cornerNode hmesh barriers ⟨(T₁, startIdx f₁), hT₁⟩) := by
        rw [← points_startIdx, ← partnerVertex_point hmesh hpf (startIdx f₁) (startIdx_ne f₁),
          cellAffine_apply_vertex, ← cornerNode_eq_of_nonBarrier_edge
            hmesh barriers hpf hnb (startIdx f₁) (startIdx_ne f₁)]
      have hend : cellAffine hmesh barriers u (hmesh.interiorPartner (T₁, f₁)).1 hT₂
          (edgeEnd T₁ f₁) = u (cornerNode hmesh barriers ⟨(T₁, endIdx f₁), hT₁⟩) := by
        rw [← points_endIdx, ← partnerVertex_point hmesh hpf (endIdx f₁) (endIdx_ne f₁),
          cellAffine_apply_vertex, ← cornerNode_eq_of_nonBarrier_edge
            hmesh barriers hpf hnb (endIdx f₁) (endIdx_ne f₁)]
      rw [hstart, hend]
  · obtain ⟨k₂, hk₂⟩ := vertex_of_mem_closedInterior_at_vertex hmesh hT₁ hT₂ hx.1 hx₂
    rw [cellAffine_apply_vertex, ← hk₂, cellAffine_apply_vertex,
      cornerNode_eq_of_vertex_mem_diff_barrierUnion hmesh barriers hT₁ hT₂ hk₂.symm hx]

/-- Pointwise evaluation of a nodal vector on `ℝ²`, vanishing outside `Ω \ barrierUnion barriers`.
-/
def nodalEval (u : ExtendedNode hmesh barriers → ℝ) (x : Vec2) : ℝ := by
  classical
  exact if hx : x ∈ Ω \ barrierUnion barriers then
    let hT : ∃ T ∈ mesh, x ∈ T.closedInterior :=
      let ⟨T, hT, hxT⟩ := mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ subset_closure hx.1)
      ⟨T, hT, hxT⟩
    cellAffine hmesh barriers u hT.choose hT.choose_spec.1 x
  else 0

/-- `nodalEval` vanishes outside `Ω \ barrierUnion barriers`. -/
theorem nodalEval_eq_zero_of_notMem (u : ExtendedNode hmesh barriers → ℝ) {x : Vec2}
    (hx : x ∉ Ω \ barrierUnion barriers) : nodalEval hmesh barriers u x = 0 := by
  classical simp [nodalEval, hx]

/-- On `T.closedInterior ∩ (Ω \ barrierUnion barriers)`, `nodalEval` equals `cellAffine`. -/
theorem nodalEval_eq_cellAffine (u : ExtendedNode hmesh barriers → ℝ) {T : Tri2} (hT : T ∈ mesh)
    {x : Vec2} (hx : x ∈ Ω \ barrierUnion barriers) (hxT : x ∈ T.closedInterior) :
    nodalEval hmesh barriers u x = cellAffine hmesh barriers u T hT x := by
  classical
  simp only [nodalEval, dite_eq_left hx]; generalize_proofs hEx hT'
  exact cellAffine_eq_of_mem_closedInterior_inter hmesh barriers u hT' hT hx hEx.choose_spec.2 hxT

/-- Every nodal evaluation belongs to `brokenP1Submodule`. -/
theorem nodalEval_mem_brokenP1Submodule (u : ExtendedNode hmesh barriers → ℝ) :
    nodalEval hmesh barriers u ∈ brokenP1Submodule Ω mesh barriers := by
  refine ⟨?_, fun x hx ↦ nodalEval_eq_zero_of_notMem hmesh barriers u hx, fun T hT ↦
    ⟨cellAffine hmesh barriers u T hT, fun x ⟨hxT, hx⟩ ↦
      nodalEval_eq_cellAffine hmesh barriers u hT hx hxT⟩⟩
  rw [continuousOn_iff_continuous_domRestrict, ← continuousOn_univ]
  let F : {T : Tri2 // T ∈ mesh} → Set ↥(Ω \ barrierUnion barriers) :=
    fun T ↦ Subtype.val ⁻¹' T.1.closedInterior
  have huniv : (Set.univ : Set ↥(Ω \ barrierUnion barriers)) = ⋃ T, F T := by
    ext ⟨x, hx⟩; simp only [F, mem_univ, mem_iUnion, mem_preimage, true_iff]
    obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ subset_closure hx.1)
    exact ⟨⟨T, hT⟩, hxT⟩
  rw [huniv]
  refine (locallyFinite_of_finite F).continuousOn_iUnion
    (fun T ↦ (isClosed_closedInterior T.1).preimage continuous_subtype_val) fun T ↦ ?_
  exact ((cellAffine hmesh barriers u T.1 T.2).continuous_of_finiteDimensional.comp
    continuous_subtype_val).continuousOn.congr fun ⟨x, hx⟩ hxT ↦
      nodalEval_eq_cellAffine hmesh barriers u T.2 hx hxT

/-- Linear map sending nodal values on `ExtendedNode` to functions in `brokenP1Submodule`. -/
def nodalToBrokenP1 :
    (ExtendedNode hmesh barriers → ℝ) →ₗ[ℝ] brokenP1Submodule Ω mesh barriers where
  toFun u := ⟨nodalEval hmesh barriers u, nodalEval_mem_brokenP1Submodule hmesh barriers u⟩
  map_add' u v := by
    ext x; by_cases hx : x ∈ Ω \ barrierUnion barriers
    · obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp
        (hmesh.iUnion_closedInterior.symm ▸ subset_closure hx.1)
      simp [nodalEval_eq_cellAffine hmesh barriers _ hT hx hxT]
    · simp [nodalEval_eq_zero_of_notMem hmesh barriers _ hx]
  map_smul' c u := by
    ext x; by_cases hx : x ∈ Ω \ barrierUnion barriers
    · obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp
        (hmesh.iUnion_closedInterior.symm ▸ subset_closure hx.1)
      simp [nodalEval_eq_cellAffine hmesh barriers _ hT hx hxT]
    · simp [nodalEval_eq_zero_of_notMem hmesh barriers _ hx]

@[simp] theorem nodalToBrokenP1_apply (u : ExtendedNode hmesh barriers → ℝ) (x : Vec2) :
    (nodalToBrokenP1 hmesh barriers u : Vec2 → ℝ) x = nodalEval hmesh barriers u x := by rfl

/-- Evaluation of `nodalToBrokenP1` inside a mesh triangle outside the barrier union. -/
theorem nodalToBrokenP1_apply_of_mem_closedInterior (u : ExtendedNode hmesh barriers → ℝ)
    {T : Tri2} (hT : T ∈ mesh) {x : Vec2}
    (hx : x ∈ Ω \ barrierUnion barriers) (hxT : x ∈ T.closedInterior) :
    (nodalToBrokenP1 hmesh barriers u : Vec2 → ℝ) x = cellAffine hmesh barriers u T hT x :=
  nodalEval_eq_cellAffine hmesh barriers u hT hx hxT

/-- `nodalToBrokenP1` vanishes outside `Ω \ barrierUnion barriers`. -/
theorem nodalToBrokenP1_apply_of_notMem (u : ExtendedNode hmesh barriers → ℝ) {x : Vec2}
    (hx : x ∉ Ω \ barrierUnion barriers) :
    (nodalToBrokenP1 hmesh barriers u : Vec2 → ℝ) x = 0 :=
  nodalEval_eq_zero_of_notMem hmesh barriers u hx

/-- Injectivity of the nodal-to-broken-`P¹` linear map for any valid barrier set. -/
theorem nodalToBrokenP1_injective (hbar : IsBarrierSet hmesh barriers) :
    Function.Injective (nodalToBrokenP1 hmesh barriers) := by
  rw [injective_iff_map_eq_zero]; intro u hu; ext i
  obtain ⟨⟨⟨T, k⟩, hT⟩, rfl⟩ := cornerNode_surjective hmesh barriers i
  have hsub : interior T.closedInterior ⊆ {x | cellAffine hmesh barriers u T hT x = 0} :=
    fun x hx ↦ by
      have hval := congrArg (fun f : brokenP1Submodule Ω mesh barriers ↦ f.1 x) hu
      rwa [nodalToBrokenP1_apply_of_mem_closedInterior hmesh barriers u hT
        (interior_closedInterior_subset_diff_barrierUnion hmesh barriers hbar hT hx)
        (interior_subset hx)] at hval
  have hcl : IsClosed {x | cellAffine hmesh barriers u T hT x = 0} := isClosed_eq
    (cellAffine hmesh barriers u T hT).continuous_of_finiteDimensional continuous_const
  have hvk : T.points k ∈ closure (interior T.closedInterior) := by
    rw [closure_interior_closedInterior]; exact vertex_mem_closedInterior T k
  have h0 : cellAffine hmesh barriers u T hT (T.points k) = 0 :=
    (hcl.closure_subset_iff.mpr hsub) hvk
  rwa [cellAffine_apply_vertex] at h0

/-- Surjectivity of the nodal-to-broken-`P¹` linear map for any valid barrier set. -/
theorem nodalToBrokenP1_surjective (hbar : IsBarrierSet hmesh barriers) :
    Function.Surjective (nodalToBrokenP1 hmesh barriers) := by
  intro v; choose rep hrep using v.2.2.2
  have hcompat : ∀ c₁ c₂ : MeshCorner mesh, DirectNonBarrierAdj hmesh barriers c₁ c₂ →
      rep c₁.1.1 c₁.2 (c₁.1.1.points c₁.1.2) = rep c₂.1.1 c₂.2 (c₂.1.1.points c₂.1.2) := by
    intro c₁ c₂ hdir
    obtain ⟨hpt, f₁, hf₁, hp, hnb, hT⟩ := (directNonBarrierAdj_iff hmesh barriers c₁ c₂).mp hdir
    have hsub := openSimplexFace_subset_diff_barrierUnion hmesh barriers hbar hp hnb
    have hface := (hmesh.interiorPartner_spec hp).2.1
    have heq_t : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (1 - t) * rep c₁.1.1 c₁.2 (edgeStart c₁.1.1 f₁) +
          t * rep c₁.1.1 c₁.2 (edgeEnd c₁.1.1 f₁) =
        (1 - t) * rep c₂.1.1 c₂.2 (edgeStart c₁.1.1 f₁) +
          t * rep c₂.1.1 c₂.2 (edgeEnd c₁.1.1 f₁) := fun t ht ↦ by
      have hof : edgeParam c₁.1.1 f₁ t ∈ openSimplexFace c₁.1.1 f₁ := by
        rw [openSimplexFace_eq_openSegment, openSegment_eq_image]
        exact ⟨t, ht, (edgeParam_def _ _ _).symm⟩
      have hsf : edgeParam c₁.1.1 f₁ t ∈ simplexFace c₁.1.1 f₁ := by
        rw [simplexFace_eq_segment, segment_eq_image]
        exact ⟨t, ⟨ht.1.le, ht.2.le⟩, (edgeParam_def _ _ _).symm⟩
      have heq := (hrep c₁.1.1 c₁.2 ⟨hsf.1, hsub hof⟩).symm.trans
        (hrep c₂.1.1 c₂.2 ⟨hT ▸ (hface ▸ hsf).1, hsub hof⟩)
      rwa [apply_edgeParam, apply_edgeParam] at heq
    have h1 := heq_t (1 / 3) ⟨by norm_num, by norm_num⟩
    have h2 := heq_t (2 / 3) ⟨by norm_num, by norm_num⟩
    rw [← hpt]
    rcases fin3_eq_or_startIdx_or_endIdx f₁ c₁.1.2 with h | h | h
    · exact (hf₁ h.symm).elim
    · rw [h, points_startIdx]; linarith
    · rw [h, points_endIdx]; linarith
  let u : ExtendedNode hmesh barriers → ℝ :=
    ExtendedNode.lift hmesh barriers (fun c : MeshCorner mesh ↦ rep c.1.1 c.2 (c.1.1.points c.1.2))
      hcompat
  refine ⟨u, by
    ext x; by_cases hx : x ∈ Ω \ barrierUnion barriers
    · obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp
        (hmesh.iUnion_closedInterior.symm ▸ subset_closure hx.1)
      rw [nodalToBrokenP1_apply_of_mem_closedInterior hmesh barriers u hT hx hxT]
      have ha : cellAffine hmesh barriers u T hT = rep T hT := by
        rw [cellAffine_def, affineMap_eq_sum_barycentricCoord T (rep T hT)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [u]
      rw [ha, ← hrep T hT ⟨hxT, hx⟩]
    · rw [nodalToBrokenP1_apply_of_notMem hmesh barriers u hx, v.2.2.1 x hx]⟩

/-- Canonical linear equivalence between nodal vectors and the broken `P¹` space. -/
def brokenP1Equiv (hbar : IsBarrierSet hmesh barriers) :
    (ExtendedNode hmesh barriers → ℝ) ≃ₗ[ℝ] brokenP1Submodule Ω mesh barriers :=
  LinearEquiv.ofBijective (nodalToBrokenP1 hmesh barriers)
    ⟨nodalToBrokenP1_injective hmesh barriers hbar,
     nodalToBrokenP1_surjective hmesh barriers hbar⟩

@[simp] theorem brokenP1Equiv_apply (hbar : IsBarrierSet hmesh barriers)
    (u : ExtendedNode hmesh barriers → ℝ) :
    brokenP1Equiv hmesh barriers hbar u = nodalToBrokenP1 hmesh barriers u := by rfl

/-- Evaluation of `brokenP1Equiv` on a mesh triangle outside the barrier union. -/
theorem brokenP1Equiv_apply_of_mem_closedInterior (hbar : IsBarrierSet hmesh barriers)
    (u : ExtendedNode hmesh barriers → ℝ) {T : Tri2} (hT : T ∈ mesh) {x : Vec2}
    (hx : x ∈ Ω \ barrierUnion barriers) (hxT : x ∈ T.closedInterior) :
    (brokenP1Equiv hmesh barriers hbar u : Vec2 → ℝ) x = cellAffine hmesh barriers u T hT x :=
  nodalToBrokenP1_apply_of_mem_closedInterior hmesh barriers u hT hx hxT

/-- `brokenP1Equiv` vanishes outside `Ω \ barrierUnion barriers`. -/
theorem brokenP1Equiv_apply_of_notMem (hbar : IsBarrierSet hmesh barriers)
    (u : ExtendedNode hmesh barriers → ℝ) {x : Vec2} (hx : x ∉ Ω \ barrierUnion barriers) :
    (brokenP1Equiv hmesh barriers hbar u : Vec2 → ℝ) x = 0 :=
  nodalToBrokenP1_apply_of_notMem hmesh barriers u hx

/-- Lagrange basis function in `brokenP1Submodule` associated with extended dual node `i`. -/
def lagrangeBasisFun (i : ExtendedNode hmesh barriers) : brokenP1Submodule Ω mesh barriers :=
  nodalToBrokenP1 hmesh barriers (lagrangeBasisVec hmesh barriers i)

theorem lagrangeBasisFun_def (i : ExtendedNode hmesh barriers) :
    lagrangeBasisFun hmesh barriers i =
      nodalToBrokenP1 hmesh barriers (lagrangeBasisVec hmesh barriers i) := by rfl

/-- On a triangle containing corner `k` of node `i`, `lagrangeBasisFun` equals `λ_k`. -/
theorem lagrangeBasisFun_apply_of_mem
    {i : ExtendedNode hmesh barriers} {T : Tri2} {hT : T ∈ mesh} {k : Fin 3}
    (hk : cornerNode hmesh barriers ⟨(T, k), hT⟩ = i) {x : Vec2}
    (hx : x ∈ Ω \ barrierUnion barriers) (hxT : x ∈ T.closedInterior) :
    (lagrangeBasisFun hmesh barriers i : Vec2 → ℝ) x = barycentricCoord T k x := by
  rw [lagrangeBasisFun_def,
    nodalToBrokenP1_apply_of_mem_closedInterior hmesh barriers _ hT hx hxT,
    cellAffine_lagrangeBasisVec_of_mem hmesh barriers hk]

/-- On a triangle having no corner of node `i`, `lagrangeBasisFun` vanishes. -/
theorem lagrangeBasisFun_apply_of_notMem
    {i : ExtendedNode hmesh barriers} {T : Tri2} {hT : T ∈ mesh}
    (h : ∀ k : Fin 3, cornerNode hmesh barriers ⟨(T, k), hT⟩ ≠ i) {x : Vec2}
    (hx : x ∈ Ω \ barrierUnion barriers) (hxT : x ∈ T.closedInterior) :
    (lagrangeBasisFun hmesh barriers i : Vec2 → ℝ) x = 0 := by
  rw [lagrangeBasisFun_def,
    nodalToBrokenP1_apply_of_mem_closedInterior hmesh barriers _ hT hx hxT,
    cellAffine_lagrangeBasisVec_of_notMem hmesh barriers h]; rfl

/-- Every broken `P¹` function expands uniquely in the extended Lagrange basis. -/
theorem eq_sum_smul_lagrangeBasisFun (hbar : IsBarrierSet hmesh barriers)
    (v : brokenP1Submodule Ω mesh barriers) :
    v = ∑ i : ExtendedNode hmesh barriers,
      (brokenP1Equiv hmesh barriers hbar).symm v i • lagrangeBasisFun hmesh barriers i := by
  simpa [map_sum, map_smul, lagrangeBasisFun_def] using
    congrArg (brokenP1Equiv hmesh barriers hbar)
      (eq_sum_smul_lagrangeBasisVec hmesh barriers ((brokenP1Equiv hmesh barriers hbar).symm v))

/-- Linear independence of the extended Lagrange basis functions in `brokenP1Submodule`. -/
theorem linearIndependent_lagrangeBasisFun (hbar : IsBarrierSet hmesh barriers) :
    LinearIndependent ℝ (lagrangeBasisFun hmesh barriers) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hsum : nodalToBrokenP1 hmesh barriers
      (∑ i : ExtendedNode hmesh barriers, g i • lagrangeBasisVec hmesh barriers i) = 0 := by
    simpa [map_sum, map_smul, lagrangeBasisFun_def] using hg
  have hvec := nodalToBrokenP1_injective hmesh barriers hbar (hsum.trans (map_zero _).symm)
  rw [← eq_sum_smul_lagrangeBasisVec hmesh barriers g] at hvec
  exact fun i ↦ congrFun hvec i

/-! ### 2. Non-Barrier Mesh Adjacency and Domain Connectedness -/

/-- Direct adjacency of two mesh triangles sharing a non-barrier interior facet. -/
def MeshNonBarrierAdj (T₁ T₂ : { T : Tri2 // T ∈ mesh }) : Prop :=
  ∃ f : Fin 3, (T₁.1, f) ∈ interiorMeshFacets Ω mesh ∧ (T₁.1, f) ∉ barriers ∧
    (hmesh.interiorPartner (T₁.1, f)).1 = T₂.1

theorem meshNonBarrierAdj_iff (T₁ T₂ : { T : Tri2 // T ∈ mesh }) :
    MeshNonBarrierAdj hmesh barriers T₁ T₂ ↔
      ∃ f : Fin 3, (T₁.1, f) ∈ interiorMeshFacets Ω mesh ∧ (T₁.1, f) ∉ barriers ∧
        (hmesh.interiorPartner (T₁.1, f)).1 = T₂.1 := by rfl

/-- If `Ω \ barrierUnion barriers` is preconnected (i.e. no region of `Ω` is enclosed by
`barriers`), then any two mesh triangles are connected by a chain of non-barrier interior facets.
-/
theorem meshNonBarrier_connected_of_isPreconnected (hbar : IsBarrierSet hmesh barriers)
    (hconn : IsPreconnected (Ω \ barrierUnion barriers))
    (T₁ T₂ : { T : Tri2 // T ∈ mesh }) :
    Relation.EqvGen (MeshNonBarrierAdj hmesh barriers) T₁ T₂ := by
  by_contra hne
  set A : Set Vec2 := ⋃ S : { T : Tri2 // T ∈ mesh },
    ⋃ (_ : Relation.EqvGen (MeshNonBarrierAdj hmesh barriers) T₁ S), S.1.closedInterior
  set B : Set Vec2 := ⋃ S : { T : Tri2 // T ∈ mesh },
    ⋃ (_ : ¬ Relation.EqvGen (MeshNonBarrierAdj hmesh barriers) T₁ S), S.1.closedInterior
  have hA : IsClosed A := isClosed_iUnion_of_finite fun S ↦
    isClosed_iUnion_of_finite fun _ ↦ isClosed_closedInterior S.1
  have hB : IsClosed B := isClosed_iUnion_of_finite fun S ↦
    isClosed_iUnion_of_finite fun _ ↦ isClosed_closedInterior S.1
  have hcov : Ω \ barrierUnion barriers ⊆ A ∪ B := by
    intro y hy
    obtain ⟨S, hS, hyS⟩ := mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ subset_closure hy.1)
    by_cases hrel : Relation.EqvGen (MeshNonBarrierAdj hmesh barriers) T₁ ⟨S, hS⟩
    · exact Or.inl (mem_iUnion.mpr ⟨⟨S, hS⟩, mem_iUnion.mpr ⟨hrel, hyS⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨S, hS⟩, mem_iUnion.mpr ⟨hrel, hyS⟩⟩)
  have hstep : ∀ c₁ c₂ : MeshCorner mesh,
      Relation.EqvGen (DirectNonBarrierAdj hmesh barriers) c₁ c₂ →
      Relation.EqvGen (MeshNonBarrierAdj hmesh barriers) ⟨c₁.1.1, c₁.2⟩ ⟨c₂.1.1, c₂.2⟩ := by
    intro c₁ c₂ h; induction h with
    | rel a b hab =>
        obtain ⟨-, f₁, -, hp, hnb, hT⟩ := (directNonBarrierAdj_iff hmesh barriers a b).mp hab
        exact Relation.EqvGen.rel _ _ ⟨f₁, hp, hnb, hT⟩
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have hdisj : (Ω \ barrierUnion barriers) ∩ (A ∩ B) = ∅ := by
    ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hy, hyA, hyB⟩
    simp only [A, B, mem_iUnion, exists_prop] at hyA hyB
    obtain ⟨S₁, hrel₁, hyS₁⟩ := hyA; obtain ⟨S₂, hrel₂, hyS₂⟩ := hyB
    have hS12 : S₁.1 ≠ S₂.1 := fun heq ↦ hrel₂ (Subtype.ext heq ▸ hrel₁)
    rcases triangle_mem_closedInterior_cases S₁.1 hyS₁ with hint | ⟨f₁, hof₁⟩ | ⟨k₁, rfl⟩
    · exact hS12 (eq_of_mem_interior_closedInterior hmesh S₁.2 S₂.2 hint hyS₂)
    · have hpf : (S₁.1, f₁) ∈ interiorMeshFacets Ω mesh := mem_interiorMeshFacets_iff.mpr
        ⟨S₁.2, fun hfr ↦ (hmesh.isOpen.frontier_eq ▸ hfr ⟨hyS₁, hof₁.1⟩).2 hy.1⟩
      have hnb : (S₁.1, f₁) ∉ barriers := fun hmem ↦
        hy.2 (mem_barrierUnion_iff.mpr ⟨(S₁.1, f₁), hmem, ⟨hyS₁, hof₁.1⟩⟩)
      have hpart := (eq_or_eq_partner_of_mem_openSimplexFace
        hmesh hpf hof₁ S₂.2 hyS₂).resolve_left hS12.symm
      exact hrel₂ (Relation.EqvGen.trans _ _ _ hrel₁
        (Relation.EqvGen.rel S₁ S₂ ⟨f₁, hpf, hnb, hpart.symm⟩))
    · obtain ⟨k₂, hk₂⟩ := vertex_of_mem_closedInterior_at_vertex hmesh S₁.2 S₂.2 hy.1 hyS₂
      have heq := (cornerNode_eq_iff hmesh barriers).mp
        (cornerNode_eq_of_vertex_mem_diff_barrierUnion hmesh barriers S₁.2 S₂.2 hk₂.symm hy)
      exact hrel₂ (Relation.EqvGen.trans _ _ _ hrel₁
        (hstep ⟨(S₁.1, k₁), S₁.2⟩ ⟨(S₂.1, k₂), S₂.2⟩ heq))
  obtain ⟨z₁, hz₁⟩ := nonempty_interior_closedInterior T₁.1
  obtain ⟨z₂, hz₂⟩ := nonempty_interior_closedInterior T₂.1
  have hz₁U : z₁ ∈ Ω \ barrierUnion barriers :=
    interior_closedInterior_subset_diff_barrierUnion hmesh barriers hbar T₁.2 hz₁
  have hz₂U : z₂ ∈ Ω \ barrierUnion barriers :=
    interior_closedInterior_subset_diff_barrierUnion hmesh barriers hbar T₂.2 hz₂
  have hz₁A : z₁ ∈ A :=
    mem_iUnion.mpr ⟨T₁, mem_iUnion.mpr ⟨Relation.EqvGen.refl T₁, interior_subset hz₁⟩⟩
  have hz₂B : z₂ ∈ B :=
    mem_iUnion.mpr ⟨T₂, mem_iUnion.mpr ⟨hne, interior_subset hz₂⟩⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn A B hA hB hcov hdisj with
    hsubA | hsubB
  · exact Set.eq_empty_iff_forall_notMem.mp hdisj z₂ ⟨hz₂U, hsubA hz₂U, hz₂B⟩
  · exact Set.eq_empty_iff_forall_notMem.mp hdisj z₁ ⟨hz₁U, hz₁A, hsubB hz₁U⟩

/-! ### 3. Reduction Without Barriers -/

private lemma exists_affineMap_of_mem_polyFunSubmodule_one {p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 1) : ∃ a : Vec2 →ᵃ[ℝ] ℝ, ∀ x : Vec2, p x = a x := by
  obtain ⟨P, hPdeg, hPeval⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
  have hdeg : P.totalDegree ≤ 1 := (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 P).mp hPdeg
  let lin : Vec2 →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ P.coeff (Finsupp.single 0 1) * x.ofLp 0 +
        P.coeff (Finsupp.single 1 1) * x.ofLp 1
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun c x ↦ by simp; ring }
  refine ⟨⟨fun x ↦ P.coeff 0 + lin x, lin, fun x y ↦ by simp [lin]; ring⟩, fun x ↦ ?_⟩
  rw [hPeval x, MvPolynomial.eval_eq']
  set S : Finset (Fin 2 →₀ ℕ) := {0, Finsupp.single 0 1, Finsupp.single 1 1}
  have hsub : P.support ⊆ S := fun m hm ↦ by
    have hle : m 0 + m 1 ≤ 1 := by
      have h1 := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1; exact h1.trans hdeg
    have hcases : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [show m = 0 by ext i; fin_cases i <;> assumption]; simp [S]
    · rw [show m = Finsupp.single 0 1 by ext i; fin_cases i <;> simp [h0, h1]]; simp [S]
    · rw [show m = Finsupp.single 1 1 by ext i; fin_cases i <;> simp [h0, h1]]; simp [S]
  rw [Finset.sum_subset hsub fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]]
  have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp at this
  have h02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    have := DFunLike.congr_fun h 1; simp at this
  have h12 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp at this
  simp [S, Finset.sum_insert, h01, h02, h12, Fin.prod_univ_two, lin]

private lemma affineMap_mem_polyFunSubmodule_one (a : Vec2 →ᵃ[ℝ] ℝ) :
    (a : Vec2 → ℝ) ∈ Module.polyFunSubmodule Vec2 1 := by
  rw [Module.mem_polyFunSubmodule_euclidean_iff]
  refine ⟨MvPolynomial.C (a 0) + MvPolynomial.C (a.linear (EuclideanSpace.single 0 1)) *
      MvPolynomial.X 0 + MvPolynomial.C (a.linear (EuclideanSpace.single 1 1)) *
      MvPolynomial.X 1, ?_, fun x ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp))))
      ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  · simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hx : x = x.ofLp 0 • EuclideanSpace.single 0 (1 : ℝ) +
        x.ofLp 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    have ha : a x = a.linear x + a 0 := by
      simpa only [vadd_eq_add, add_zero] using a.map_vadd (0 : Vec2) x
    rw [ha]; conv_lhs => rw [hx]
    simp only [map_add, map_smul, smul_eq_mul]; ring

/-- Every conforming `P¹`-Lagrange function restricts on `Ω` to `brokenP1Submodule Ω mesh ∅`. -/
theorem indicator_mem_brokenP1Submodule_empty {v : Vec2 → ℝ}
    (hv : v ∈ lagrangeSimplexSubmodule Ω mesh 1) : Ω.indicator v ∈ brokenP1Submodule Ω mesh ∅ := by
  obtain ⟨hcont, hpoly⟩ := mem_lagrangeSimplexSubmodule_iff.mp hv
  rw [mem_brokenP1Submodule_iff, barrierUnion_empty, sdiff_empty]
  refine ⟨(hcont.mono subset_closure).congr fun x hx ↦ indicator_of_mem hx v,
    fun x hx ↦ indicator_of_notMem hx v, fun T hT ↦ ?_⟩
  obtain ⟨p, hp_mem, hp_eq⟩ := hpoly T hT
  obtain ⟨a, ha⟩ := exists_affineMap_of_mem_polyFunSubmodule_one hp_mem
  exact ⟨a, fun x ⟨hxT, hxΩ⟩ ↦ by rw [indicator_of_mem hxΩ, hp_eq hxT, ha x]⟩

/-- Characterization of the barrier-free broken `P¹` space on `Ω`. -/
theorem mem_brokenP1Submodule_empty_iff {w : Vec2 → ℝ} :
    w ∈ brokenP1Submodule Ω mesh ∅ ↔ ContinuousOn w Ω ∧ (∀ x ∉ Ω, w x = 0) ∧
      ∀ T ∈ mesh, ∃ a : Vec2 →ᵃ[ℝ] ℝ, Set.EqOn w a (T.closedInterior ∩ Ω) := by
  simp [mem_brokenP1Submodule_iff]

/-- Every element of `brokenP1Submodule Ω mesh ∅` is continuous on `Ω` and degree-`1` polynomial
on each `T.closedInterior ∩ Ω`. -/
theorem brokenP1Submodule_empty_piecewise_polyFun {w : Vec2 → ℝ}
    (hw : w ∈ brokenP1Submodule Ω mesh ∅) : ContinuousOn w Ω ∧
      ∀ T ∈ mesh, ∃ p ∈ Module.polyFunSubmodule Vec2 1, Set.EqOn w p (T.closedInterior ∩ Ω) := by
  obtain ⟨hcont, -, haff⟩ := mem_brokenP1Submodule_empty_iff.mp hw
  exact ⟨hcont, fun T hT ↦
    let ⟨a, ha⟩ := haff T hT; ⟨a, affineMap_mem_polyFunSubmodule_one a, ha⟩⟩

end BrokenSubmodule

end Papers.arxiv_2404_18338

end
