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

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.BarycentricCalculus.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace

/-!
# Barrier Facets, Extended Dual Nodes, and Cellwise Affine Functions

Formalizes the combinatorial and geometric infrastructure for the extended Box-DFM with
low-permeable barriers from Xu and Gläser (`arXiv:2404.18338v1`, Section 3.2): symmetric interior
barrier facet sets `IsBarrierSet`, geometric barrier union `barrierUnion`, interior-facet endpoint
matching `partnerVertex`, extended dual-node quotient `ExtendedNode` (preserving undivided barrier
tips), cellwise affine functions `cellAffine`, cellwise gradients `cellGrad`, and Kronecker-delta
Lagrange nodal vectors `lagrangeBasisVec`, proved entirely under standard Lean axioms.

## Main declarations

* `startIdx`, `endIdx`, `simplexFace_eq_segment`, `openSimplexFace_eq_openSegment`.
* `IsBarrierSet`, `isBarrierSet_empty`, `IsBarrierSet.partner_mem_iff`, `barrierUnion`,
  `isClosed_barrierUnion`, `isOpen_diff_barrierUnion`.
* `existsUnique_partnerVertex`, `partnerVertex`, `partnerVertex_involutive`,
  `partnerVertex_start_end_cases`, `edge_endpoints_interiorPartner`,
  `edgeLength_interiorPartner`, `openSimplexFace_interiorPartner`.
* `MeshCorner`, `meshCornerEquiv`, `finite_meshCorner`, `DirectNonBarrierAdj`,
  `DirectNonBarrierAdj.symm`, `cornerSetoid`, `ExtendedNode`, `cornerNode`, `nodePoint`,
  `cornerNode_inj_on_triangle`, `cornerNode_eq_of_nonBarrier_edge`.
* `cellAffine`, `cellGrad`, `cellGrad_eq_zero_iff_const_corners`, `lagrangeBasisVec`,
  `cellAffine_lagrangeBasisVec_of_mem`, `cellAffine_lagrangeBasisVec_of_notMem`,
  `cellGrad_lagrangeBasisVec_of_mem`, `cellGrad_lagrangeBasisVec_of_notMem`,
  `sum_lagrangeBasisVec_eq_one`, `eq_sum_smul_lagrangeBasisVec`.

## Source correspondence

* `main.tex` (`arXiv:2404.18338v1`): Section 3.2
  (`\label{eq:ExFEMSpace}`, barrier-tip undividedness).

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

/-! ### 1. Edge Indices, Barrier Facets, and Interior-Facet Endpoint Matching -/

/-- Starting vertex index of the edge opposite face `f` on a triangle. -/
def startIdx (f : Fin 3) : Fin 3 := finRotate 3 f

/-- Ending vertex index of the edge opposite face `f` on a triangle. -/
def endIdx (f : Fin 3) : Fin 3 := finRotate 3 (finRotate 3 f)

theorem startIdx_def (f : Fin 3) : startIdx f = finRotate 3 f := by rfl

theorem endIdx_def (f : Fin 3) : endIdx f = finRotate 3 (finRotate 3 f) := by rfl

@[simp] theorem startIdx_ne (f : Fin 3) : startIdx f ≠ f := by fin_cases f <;> decide

@[simp] theorem endIdx_ne (f : Fin 3) : endIdx f ≠ f := by fin_cases f <;> decide

@[simp] theorem startIdx_ne_endIdx (f : Fin 3) : startIdx f ≠ endIdx f := by
  fin_cases f <;> decide

/-- Exhaustive three-way case split of a vertex index relative to a face `f`. -/
theorem fin3_eq_or_startIdx_or_endIdx (f k : Fin 3) :
    k = f ∨ k = startIdx f ∨ k = endIdx f := by fin_cases f <;> fin_cases k <;> decide

@[simp, grind =] theorem points_startIdx (T : Tri2) (f : Fin 3) :
    T.points (startIdx f) = edgeStart T f := by rw [startIdx_def, edgeStart_def]

@[simp, grind =] theorem points_endIdx (T : Tri2) (f : Fin 3) :
    T.points (endIdx f) = edgeEnd T f := by rw [endIdx_def, edgeEnd_def]

@[simp] theorem barycentricCoord_edgeParam_startIdx (T : Tri2) (f : Fin 3) (t : ℝ) :
    barycentricCoord T (startIdx f) (edgeParam T f t) = 1 - t := by
  have h : startIdx f = f + 1 := by fin_cases f <;> decide
  rw [h, barycentricCoord_edgeParam_rot]

@[simp] theorem barycentricCoord_edgeParam_endIdx (T : Tri2) (f : Fin 3) (t : ℝ) :
    barycentricCoord T (endIdx f) (edgeParam T f t) = t := by
  have h : endIdx f = f + 1 + 1 := by fin_cases f <;> decide
  rw [h, barycentricCoord_edgeParam_rot_rot]

private lemma sum_fin3_eq_face_start_end {M : Type*} [AddCommMonoid M]
    (f : Fin 3) (g : Fin 3 → M) :
    ∑ k : Fin 3, g k = g f + g (startIdx f) + g (endIdx f) := by
  rw [Fin.sum_univ_three]; fin_cases f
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

private lemma barycentricCoord_le_one_of_mem (T : Tri2) {x : Vec2} (hx : x ∈ T.closedInterior)
    (k : Fin 3) : barycentricCoord T k x ≤ 1 := by
  have hnn := (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx
  have hs := sum_barycentricCoord T x; rw [sum_fin3_eq_face_start_end k] at hs
  linarith [hnn (startIdx k), hnn (endIdx k)]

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

/-- A closed triangle facet coincides with the closed segment between its two edge endpoints. -/
theorem simplexFace_eq_segment (T : Tri2) (f : Fin 3) :
    simplexFace T f = segment ℝ (edgeStart T f) (edgeEnd T f) := by
  ext x; rw [mem_simplexFace_iff, mem_closedInterior_iff_barycentricCoord_nonneg, segment_eq_image]
  refine ⟨fun ⟨hnn, h0⟩ ↦ ?_, fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦ ?_⟩
  · have hsum := sum_barycentricCoord T x
    rw [sum_fin3_eq_face_start_end f, h0, zero_add] at hsum
    refine ⟨barycentricCoord T (endIdx f) x, ⟨hnn _, by linarith [hnn (startIdx f)]⟩, ?_⟩
    dsimp only; rw [← edgeParam_def]
    exact (eq_edgeParam_of_barycentricCoord_zero T f h0).symm
  · subst htx; dsimp only; rw [← edgeParam_def]
    refine ⟨fun k ↦ ?_, barycentricCoord_edgeParam_self T f t⟩
    rcases fin3_eq_or_startIdx_or_endIdx f k with rfl | rfl | rfl
    · simp [barycentricCoord_edgeParam_self]
    · rw [barycentricCoord_edgeParam_startIdx]; linarith
    · rw [barycentricCoord_edgeParam_endIdx]; exact ht0

/-- An open triangle facet coincides with the open segment between its two edge endpoints. -/
theorem openSimplexFace_eq_openSegment (T : Tri2) (f : Fin 3) :
    openSimplexFace T f = openSegment ℝ (edgeStart T f) (edgeEnd T f) := by
  ext x; rw [mem_openSimplexFace_iff, openSegment_eq_image]
  refine ⟨fun ⟨h0, hpos⟩ ↦ ?_, fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦ ?_⟩
  · have hsum := sum_barycentricCoord T x
    rw [sum_fin3_eq_face_start_end f, h0, zero_add] at hsum
    refine ⟨barycentricCoord T (endIdx f) x,
      ⟨hpos _ (endIdx_ne f), by linarith [hpos (startIdx f) (startIdx_ne f)]⟩, ?_⟩
    dsimp only; rw [← edgeParam_def]
    exact (eq_edgeParam_of_barycentricCoord_zero T f h0).symm
  · subst htx; dsimp only; rw [← edgeParam_def]
    refine ⟨barycentricCoord_edgeParam_self T f t, fun k hk ↦ ?_⟩
    rcases fin3_eq_or_startIdx_or_endIdx f k with rfl | rfl | rfl
    · exact (hk rfl).elim
    · rw [barycentricCoord_edgeParam_startIdx]; linarith
    · rw [barycentricCoord_edgeParam_endIdx]; exact ht0

section MeshContext

variable {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}

/-- Symmetric subset of interior mesh facets representing low-permeable barriers. -/
structure IsBarrierSet (hmesh : IsConformingMesh Ω mesh σ Q)
    (barriers : Finset (Tri2 × Fin 3)) : Prop where
  /-- Every barrier facet is an interior facet of the conforming mesh. -/
  subset_interior : barriers ⊆ interiorMeshFacets Ω mesh
  /-- Barrier membership is symmetric under the interior-facet partner involution. -/
  partner_mem : ∀ {p}, p ∈ barriers → hmesh.interiorPartner p ∈ barriers

/-- The empty barrier set is valid on any conforming mesh. -/
theorem isBarrierSet_empty (hmesh : IsConformingMesh Ω mesh σ Q) : IsBarrierSet hmesh ∅ :=
  ⟨Finset.empty_subset _, fun h ↦ (Finset.notMem_empty _ h).elim⟩

/-- Partner membership in a barrier set is equivalent to membership of the original facet. -/
theorem IsBarrierSet.partner_mem_iff {hmesh : IsConformingMesh Ω mesh σ Q}
    {barriers : Finset (Tri2 × Fin 3)} (hbar : IsBarrierSet hmesh barriers) {p : Tri2 × Fin 3}
    (hp : p ∈ interiorMeshFacets Ω mesh) : hmesh.interiorPartner p ∈ barriers ↔ p ∈ barriers :=
  ⟨fun h ↦ by simpa [hmesh.interiorPartner_interiorPartner hp] using hbar.partner_mem h,
   hbar.partner_mem⟩

/-- Geometric union of all closed facets belonging to a barrier set. -/
def barrierUnion (barriers : Finset (Tri2 × Fin 3)) : Set Vec2 :=
  ⋃ p ∈ barriers, simplexFace p.1 p.2

theorem barrierUnion_def (barriers : Finset (Tri2 × Fin 3)) :
    barrierUnion barriers = ⋃ p ∈ barriers, simplexFace p.1 p.2 := by rfl

@[simp, grind =] theorem mem_barrierUnion_iff {barriers : Finset (Tri2 × Fin 3)} {x : Vec2} :
    x ∈ barrierUnion barriers ↔ ∃ p ∈ barriers, x ∈ simplexFace p.1 p.2 := by
  simp only [barrierUnion_def, mem_iUnion, exists_prop]

@[simp, grind =] theorem barrierUnion_empty : barrierUnion (∅ : Finset (Tri2 × Fin 3)) = ∅ := by
  ext x; simp

/-- The barrier union is closed in `ℝ²`. -/
theorem isClosed_barrierUnion (barriers : Finset (Tri2 × Fin 3)) :
    IsClosed (barrierUnion barriers) :=
  isClosed_biUnion_finset fun p _ ↦ isClosed_simplexFace p.1 p.2

/-- Removing the barrier union from the open domain leaves an open set. -/
theorem isOpen_diff_barrierUnion (hmesh : IsConformingMesh Ω mesh σ Q)
    (barriers : Finset (Tri2 × Fin 3)) : IsOpen (Ω \ barrierUnion barriers) :=
  hmesh.isOpen.sdiff (isClosed_barrierUnion barriers)

variable (hmesh : IsConformingMesh Ω mesh σ Q)

private lemma vertex_mem_closedInterior (T : Tri2) (k : Fin 3) : T.points k ∈ T.closedInterior :=
  (mem_closedInterior_iff_barycentricCoord_nonneg T _).mpr fun j ↦ by
    rw [barycentricCoord_apply_vertex]; split_ifs <;> norm_num

/-- Every vertex on an interior facet has a unique matching vertex on the partner triangle. -/
theorem existsUnique_partnerVertex {p : Tri2 × Fin 3} (hp : p ∈ interiorMeshFacets Ω mesh)
    (k : Fin 3) (hk : k ≠ p.2) :
    ∃! k' : Fin 3, k' ≠ (hmesh.interiorPartner p).2 ∧
      (hmesh.interiorPartner p).1.points k' = p.1.points k := by
  set q := hmesh.interiorPartner p
  have hface : simplexFace p.1 p.2 = simplexFace q.1 q.2 := (hmesh.interiorPartner_spec hp).2.1
  have hpk : p.1.points k ∈ simplexFace q.1 q.2 := hface ▸ mem_simplexFace_iff.mpr
    ⟨vertex_mem_closedInterior p.1 k, by
      rw [barycentricCoord_apply_vertex, ite_eq_right_iff.mpr fun h ↦ (hk h.symm).elim]⟩
  have hparam := eq_edgeParam_of_barycentricCoord_zero q.1 q.2 hpk.2
  set t := barycentricCoord q.1 (endIdx q.2) (p.1.points k)
  have ht0 : 0 ≤ t := (mem_closedInterior_iff_barycentricCoord_nonneg q.1 _).mp hpk.1 _
  have ht1 : t ≤ 1 := barycentricCoord_le_one_of_mem q.1 hpk.1 _
  have hs_mem : edgeStart q.1 q.2 ∈ simplexFace p.1 p.2 :=
    hface ▸ (simplexFace_eq_segment q.1 q.2).symm ▸ left_mem_segment ℝ _ _
  have he_mem : edgeEnd q.1 q.2 ∈ simplexFace p.1 p.2 :=
    hface ▸ (simplexFace_eq_segment q.1 q.2).symm ▸ right_mem_segment ℝ _ _
  have huniq : ∀ k₁ k₂ : Fin 3, q.1.points k₁ = p.1.points k →
      q.1.points k₂ = p.1.points k → k₁ = k₂ :=
    fun k₁ k₂ h₁ h₂ ↦ q.1.independent.injective (h₁.trans h₂.symm)
  rcases ht0.eq_or_lt with ht0' | ht0'
  · have hpt : q.1.points (startIdx q.2) = p.1.points k := by
      rw [hparam, ← ht0', edgeParam_zero, points_startIdx]
    exact ⟨startIdx q.2, ⟨startIdx_ne q.2, hpt⟩, fun k' ⟨_, hk'⟩ ↦ huniq k' _ hk' hpt⟩
  · rcases ht1.eq_or_lt with ht1' | ht1'
    · have hpt : q.1.points (endIdx q.2) = p.1.points k := by
        rw [hparam, ht1', edgeParam_one, points_endIdx]
      exact ⟨endIdx q.2, ⟨endIdx_ne q.2, hpt⟩, fun k' ⟨_, hk'⟩ ↦ huniq k' _ hk' hpt⟩
    · exfalso
      have haff := congrArg (barycentricCoord p.1 k) hparam
      rw [barycentricCoord_apply_vertex, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        apply_edgeParam] at haff
      have hcs := barycentricCoord_le_one_of_mem p.1 hs_mem.1 k
      have hce := barycentricCoord_le_one_of_mem p.1 he_mem.1 k
      have heq := (eq_vertex_of_barycentricCoord_eq_one p.1 hs_mem.1 (by nlinarith)).trans
        (eq_vertex_of_barycentricCoord_eq_one p.1 he_mem.1 (by nlinarith)).symm
      rw [← points_startIdx, ← points_endIdx] at heq
      exact startIdx_ne_endIdx q.2 (q.1.independent.injective heq)

/-- Unique vertex index on the partner triangle matching vertex `k ≠ p.2` on an interior facet. -/
def partnerVertex {p : Tri2 × Fin 3} (hp : p ∈ interiorMeshFacets Ω mesh)
    (k : Fin 3) (hk : k ≠ p.2) : Fin 3 := (existsUnique_partnerVertex hmesh hp k hk).choose

/-- The partner vertex index is distinct from the partner facet's opposite face index. -/
theorem partnerVertex_ne {p : Tri2 × Fin 3} (hp : p ∈ interiorMeshFacets Ω mesh)
    (k : Fin 3) (hk : k ≠ p.2) : partnerVertex hmesh hp k hk ≠ (hmesh.interiorPartner p).2 :=
  (existsUnique_partnerVertex hmesh hp k hk).choose_spec.1.1

@[simp, grind =] theorem partnerVertex_point {p : Tri2 × Fin 3}
    (hp : p ∈ interiorMeshFacets Ω mesh) (k : Fin 3) (hk : k ≠ p.2) :
    (hmesh.interiorPartner p).1.points (partnerVertex hmesh hp k hk) = p.1.points k :=
  (existsUnique_partnerVertex hmesh hp k hk).choose_spec.1.2

/-- Uniqueness characterization of `partnerVertex` by matching geometric coordinates. -/
theorem partnerVertex_eq_of_point {p : Tri2 × Fin 3} (hp : p ∈ interiorMeshFacets Ω mesh)
    {k k' : Fin 3} (hk : k ≠ p.2) (hk' : k' ≠ (hmesh.interiorPartner p).2)
    (hpt : (hmesh.interiorPartner p).1.points k' = p.1.points k) :
    partnerVertex hmesh hp k hk = k' :=
  ((existsUnique_partnerVertex hmesh hp k hk).choose_spec.2 k' ⟨hk', hpt⟩).symm

/-- Applying `partnerVertex` twice across an interior facet and its partner recovers `k`. -/
theorem partnerVertex_involutive {p : Tri2 × Fin 3} (hp : p ∈ interiorMeshFacets Ω mesh)
    (k : Fin 3) (hk : k ≠ p.2) :
    partnerVertex hmesh (hmesh.interiorPartner_spec hp).1 (partnerVertex hmesh hp k hk)
      (partnerVertex_ne hmesh hp k hk) = k := by
  have hinv := hmesh.interiorPartner_interiorPartner hp
  exact partnerVertex_eq_of_point hmesh (hmesh.interiorPartner_spec hp).1
    (partnerVertex_ne hmesh hp k hk) (by rw [hinv]; exact hk) (by rw [hinv, partnerVertex_point])

/-- Across an interior facet, `partnerVertex` either preserves or reverses start/end indices. -/
theorem partnerVertex_start_end_cases {p : Tri2 × Fin 3} (hp : p ∈ interiorMeshFacets Ω mesh) :
    let q := hmesh.interiorPartner p
    (partnerVertex hmesh hp (startIdx p.2) (startIdx_ne p.2) = startIdx q.2 ∧
     partnerVertex hmesh hp (endIdx p.2) (endIdx_ne p.2) = endIdx q.2) ∨
    (partnerVertex hmesh hp (startIdx p.2) (startIdx_ne p.2) = endIdx q.2 ∧
     partnerVertex hmesh hp (endIdx p.2) (endIdx_ne p.2) = startIdx q.2) := by
  dsimp only; set q := hmesh.interiorPartner p
  set s' := partnerVertex hmesh hp (startIdx p.2) (startIdx_ne p.2)
  set e' := partnerVertex hmesh hp (endIdx p.2) (endIdx_ne p.2)
  have hne : s' ≠ e' := fun h ↦
    startIdx_ne_endIdx p.2 (p.1.independent.injective (by
      rw [← partnerVertex_point hmesh hp (startIdx p.2) (startIdx_ne p.2)]
      dsimp only [s', e'] at h
      rw [h, partnerVertex_point]))
  rcases fin3_eq_or_startIdx_or_endIdx q.2 s' with hs | hs | hs
  · exact (partnerVertex_ne hmesh hp _ _ hs).elim
  · rcases fin3_eq_or_startIdx_or_endIdx q.2 e' with he | he | he
    · exact (partnerVertex_ne hmesh hp _ _ he).elim
    · exact (hne (hs.trans he.symm)).elim
    · exact Or.inl ⟨hs, he⟩
  · rcases fin3_eq_or_startIdx_or_endIdx q.2 e' with he | he | he
    · exact (partnerVertex_ne hmesh hp _ _ he).elim
    · exact Or.inr ⟨hs, he⟩
    · exact (hne (hs.trans he.symm)).elim

/-- Across an interior facet, the two triangles share the same pair of edge endpoints. -/
theorem edge_endpoints_interiorPartner {p : Tri2 × Fin 3} (hp : p ∈ interiorMeshFacets Ω mesh) :
    let q := hmesh.interiorPartner p
    (edgeStart q.1 q.2 = edgeStart p.1 p.2 ∧ edgeEnd q.1 q.2 = edgeEnd p.1 p.2) ∨
    (edgeStart q.1 q.2 = edgeEnd p.1 p.2 ∧ edgeEnd q.1 q.2 = edgeStart p.1 p.2) := by
  dsimp only
  rcases partnerVertex_start_end_cases hmesh hp with ⟨hs, he⟩ | ⟨hs, he⟩
  · exact Or.inl ⟨by rw [← points_startIdx, ← hs, partnerVertex_point, points_startIdx],
      by rw [← points_endIdx, ← he, partnerVertex_point, points_endIdx]⟩
  · exact Or.inr ⟨by rw [← points_startIdx, ← he, partnerVertex_point, points_endIdx],
      by rw [← points_endIdx, ← hs, partnerVertex_point, points_startIdx]⟩

/-- Across an interior facet, the partner facet has the same edge length. -/
theorem edgeLength_interiorPartner {p : Tri2 × Fin 3} (hp : p ∈ interiorMeshFacets Ω mesh) :
    edgeLength (hmesh.interiorPartner p).1 (hmesh.interiorPartner p).2 = edgeLength p.1 p.2 := by
  rw [edgeLength_def, edgeLength_def]
  rcases edge_endpoints_interiorPartner hmesh hp with ⟨hs, he⟩ | ⟨hs, he⟩
  · rw [hs, he]
  · rw [hs, he, norm_sub_rev]

/-- Across an interior facet, the partner facet has the same open simplex face. -/
theorem openSimplexFace_interiorPartner {p : Tri2 × Fin 3} (hp : p ∈ interiorMeshFacets Ω mesh) :
    openSimplexFace (hmesh.interiorPartner p).1 (hmesh.interiorPartner p).2 =
      openSimplexFace p.1 p.2 := by
  rw [openSimplexFace_eq_openSegment, openSimplexFace_eq_openSegment]
  rcases edge_endpoints_interiorPartner hmesh hp with ⟨hs, he⟩ | ⟨hs, he⟩
  · rw [hs, he]
  · rw [hs, he, openSegment_symm]

/-! ### 2. Mesh Corners, Non-Barrier Equivalence, and Extended Dual Nodes -/

/-- A triangle-vertex corner `(T, k)` with `T ∈ mesh`. -/
abbrev MeshCorner (mesh : Finset Tri2) := { c : Tri2 × Fin 3 // c.1 ∈ mesh }

/-- Equivalence between mesh corners and pairs of a mesh triangle and a local vertex index. -/
def meshCornerEquiv (mesh : Finset Tri2) :
    MeshCorner mesh ≃ { T : Tri2 // T ∈ mesh } × Fin 3 where
  toFun c := (⟨c.1.1, c.2⟩, c.1.2)
  invFun x := ⟨(x.1.1, x.2), x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The type of triangle-vertex corners of a finite triangulation is finite. -/
theorem finite_meshCorner (mesh : Finset Tri2) : Finite (MeshCorner mesh) :=
  Finite.of_equiv _ (meshCornerEquiv mesh).symm

variable (barriers : Finset (Tri2 × Fin 3))

/-- Direct non-barrier adjacency of two corners sharing a vertex across a non-barrier edge. -/
def DirectNonBarrierAdj (c₁ c₂ : MeshCorner mesh) : Prop :=
  c₁.1.1.points c₁.1.2 = c₂.1.1.points c₂.1.2 ∧
    ∃ f₁ : Fin 3, f₁ ≠ c₁.1.2 ∧ (c₁.1.1, f₁) ∈ interiorMeshFacets Ω mesh ∧
      (c₁.1.1, f₁) ∉ barriers ∧ (hmesh.interiorPartner (c₁.1.1, f₁)).1 = c₂.1.1

theorem directNonBarrierAdj_iff (c₁ c₂ : MeshCorner mesh) :
    DirectNonBarrierAdj hmesh barriers c₁ c₂ ↔
      c₁.1.1.points c₁.1.2 = c₂.1.1.points c₂.1.2 ∧
        ∃ f₁ : Fin 3, f₁ ≠ c₁.1.2 ∧ (c₁.1.1, f₁) ∈ interiorMeshFacets Ω mesh ∧
          (c₁.1.1, f₁) ∉ barriers ∧ (hmesh.interiorPartner (c₁.1.1, f₁)).1 = c₂.1.1 := by rfl

/-- Direct non-barrier adjacency is symmetric when the barrier set is partner-symmetric. -/
theorem DirectNonBarrierAdj.symm {hmesh : IsConformingMesh Ω mesh σ Q}
    {barriers : Finset (Tri2 × Fin 3)} (hbar : IsBarrierSet hmesh barriers)
    {c₁ c₂ : MeshCorner mesh} (h : DirectNonBarrierAdj hmesh barriers c₁ c₂) :
    DirectNonBarrierAdj hmesh barriers c₂ c₁ := by
  obtain ⟨hpt, f₁, hf₁, hp, hnb, hT⟩ := h
  set q := hmesh.interiorPartner (c₁.1.1, f₁)
  have hqeq : (c₂.1.1, q.2) = q := Prod.ext hT.symm rfl
  have hk' : partnerVertex hmesh hp c₁.1.2 hf₁.symm = c₂.1.2 := by
    have h1 := partnerVertex_point hmesh hp c₁.1.2 hf₁.symm
    change q.1.points _ = c₁.1.1.points c₁.1.2 at h1
    rw [hT, hpt] at h1; exact c₂.1.1.independent.injective h1
  refine ⟨hpt.symm, q.2, fun heq ↦ partnerVertex_ne hmesh hp c₁.1.2 hf₁.symm (hk'.trans heq.symm),
    ?_, ?_, ?_⟩
  · rw [hqeq]; exact (hmesh.interiorPartner_spec hp).1
  · intro hm
    rw [hqeq] at hm
    exact hnb ((hbar.partner_mem_iff hp).mp hm)
  · rw [hqeq, hmesh.interiorPartner_interiorPartner hp]

/-- Equivalence relation on mesh corners generated by crossing non-barrier interior edges. -/
def cornerSetoid : Setoid (MeshCorner mesh) :=
  Relation.EqvGen.setoid (DirectNonBarrierAdj hmesh barriers)

theorem cornerSetoid_iff {c₁ c₂ : MeshCorner mesh} :
    (cornerSetoid hmesh barriers).r c₁ c₂ ↔
      Relation.EqvGen (DirectNonBarrierAdj hmesh barriers) c₁ c₂ := by rfl

/-- Extended dual nodes obtained by gluing mesh corners across non-barrier interior edges. -/
def ExtendedNode : Type := Quotient (cornerSetoid hmesh barriers)

/-- Canonical quotient map sending a mesh corner to its extended dual node. -/
def cornerNode (c : MeshCorner mesh) : ExtendedNode hmesh barriers :=
  Quotient.mk (cornerSetoid hmesh barriers) c

/-- Every extended dual node is represented by at least one mesh corner. -/
theorem cornerNode_surjective : Function.Surjective (cornerNode hmesh barriers) :=
  Quotient.mk_surjective

theorem cornerNode_eq_iff {c₁ c₂ : MeshCorner mesh} :
    cornerNode hmesh barriers c₁ = cornerNode hmesh barriers c₂ ↔
      Relation.EqvGen (DirectNonBarrierAdj hmesh barriers) c₁ c₂ := Quotient.eq

/-- Barrier-tip undividedness: corners linked by a chain of non-barrier adjacencies coincide. -/
theorem cornerNode_eq_of_eqvGen {c₁ c₂ : MeshCorner mesh}
    (h : Relation.EqvGen (DirectNonBarrierAdj hmesh barriers) c₁ c₂) :
    cornerNode hmesh barriers c₁ = cornerNode hmesh barriers c₂ :=
  (cornerNode_eq_iff hmesh barriers).mpr h

/-- Directly non-barrier-adjacent corners represent the same extended dual node. -/
theorem cornerNode_eq_of_directAdj {c₁ c₂ : MeshCorner mesh}
    (h : DirectNonBarrierAdj hmesh barriers c₁ c₂) :
    cornerNode hmesh barriers c₁ = cornerNode hmesh barriers c₂ :=
  cornerNode_eq_of_eqvGen hmesh barriers (Relation.EqvGen.rel _ _ h)

/-- Universal property of the extended dual-node quotient: any function on mesh corners invariant
under `DirectNonBarrierAdj` descends uniquely to `ExtendedNode`. -/
def ExtendedNode.lift {α : Sort*} (f : MeshCorner mesh → α)
    (hf : ∀ c₁ c₂, DirectNonBarrierAdj hmesh barriers c₁ c₂ → f c₁ = f c₂) :
    ExtendedNode hmesh barriers → α :=
  Quotient.lift f fun _ _ h ↦ by
    induction h with
    | rel _ _ hr => exact hf _ _ hr
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

@[simp] theorem ExtendedNode.lift_cornerNode {α : Sort*} (f : MeshCorner mesh → α)
    (hf : ∀ c₁ c₂, DirectNonBarrierAdj hmesh barriers c₁ c₂ → f c₁ = f c₂) (c : MeshCorner mesh) :
    ExtendedNode.lift hmesh barriers f hf (cornerNode hmesh barriers c) = f c := by rfl

/-- Finiteness of the set of extended dual nodes on a finite conforming mesh. -/
noncomputable instance instFintypeExtendedNode : Fintype (ExtendedNode hmesh barriers) := by
  classical
  have : Finite (MeshCorner mesh) := finite_meshCorner mesh
  have : Finite (ExtendedNode hmesh barriers) :=
    Finite.of_surjective (cornerNode hmesh barriers) (cornerNode_surjective hmesh barriers)
  exact Fintype.ofFinite _

/-- Classical decidable equality on extended dual nodes. -/
noncomputable instance instDecidableEqExtendedNode : DecidableEq (ExtendedNode hmesh barriers) :=
  Classical.decEq _

/-- Nonemptiness of the extended dual node set inherited from mesh nonemptiness. -/
instance instNonemptyExtendedNode : Nonempty (ExtendedNode hmesh barriers) :=
  let ⟨T, hT⟩ := hmesh.nonempty; ⟨cornerNode hmesh barriers ⟨(T, 0), hT⟩⟩

private lemma point_eq_of_eqvGen {c₁ c₂ : MeshCorner mesh}
    (h : Relation.EqvGen (DirectNonBarrierAdj hmesh barriers) c₁ c₂) :
    c₁.1.1.points c₁.1.2 = c₂.1.1.points c₂.1.2 := by
  induction h with
  | rel _ _ hrel => exact hrel.1
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Geometric location in `ℝ²` of an extended dual node. -/
def nodePoint : ExtendedNode hmesh barriers → Vec2 :=
  Quotient.lift (fun c : MeshCorner mesh ↦ c.1.1.points c.1.2)
    (fun _ _ h ↦ point_eq_of_eqvGen hmesh barriers h)

@[simp, grind =] theorem nodePoint_cornerNode (c : MeshCorner mesh) :
    nodePoint hmesh barriers (cornerNode hmesh barriers c) = c.1.1.points c.1.2 := by rfl

/-- Distinct vertices of the same triangle map to distinct extended dual nodes. -/
theorem cornerNode_inj_on_triangle {T : Tri2} (hT : T ∈ mesh) {k₁ k₂ : Fin 3}
    (h : cornerNode hmesh barriers ⟨(T, k₁), hT⟩ = cornerNode hmesh barriers ⟨(T, k₂), hT⟩) :
    k₁ = k₂ :=
  T.independent.injective (by simpa using congrArg (nodePoint hmesh barriers) h)

/-- Across any non-barrier interior facet, matching corners represent the same extended node. -/
theorem cornerNode_eq_of_nonBarrier_edge {p : Tri2 × Fin 3} (hp : p ∈ interiorMeshFacets Ω mesh)
    (hnb : p ∉ barriers) (k : Fin 3) (hk : k ≠ p.2) :
    cornerNode hmesh barriers ⟨(p.1, k), (mem_interiorMeshFacets_iff.mp hp).1⟩ =
      cornerNode hmesh barriers
        ⟨((hmesh.interiorPartner p).1, partnerVertex hmesh hp k hk),
         (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hp).1).1⟩ :=
  cornerNode_eq_of_directAdj hmesh barriers
    ⟨(partnerVertex_point hmesh hp k hk).symm, p.2, hk.symm, hp, hnb, rfl⟩

/-! ### 3. Cellwise Affine Functions, Gradients, and Lagrange Basis Vectors -/

/-- Cellwise affine function on triangle `T` determined by a nodal vector on `ExtendedNode`. -/
def cellAffine (u : ExtendedNode hmesh barriers → ℝ) (T : Tri2) (hT : T ∈ mesh) : Vec2 →ᵃ[ℝ] ℝ :=
  ∑ k : Fin 3, u (cornerNode hmesh barriers ⟨(T, k), hT⟩) • barycentricCoord T k

theorem cellAffine_def (u : ExtendedNode hmesh barriers → ℝ) (T : Tri2) (hT : T ∈ mesh) :
    cellAffine hmesh barriers u T hT =
      ∑ k : Fin 3, u (cornerNode hmesh barriers ⟨(T, k), hT⟩) • barycentricCoord T k := by rfl

private lemma fin3_affineMap_sum_apply (f : Fin 3 → Vec2 →ᵃ[ℝ] ℝ) (x : Vec2) :
    (∑ k : Fin 3, f k) x = ∑ k : Fin 3, f k x := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]; rfl

@[simp] theorem cellAffine_apply (u : ExtendedNode hmesh barriers → ℝ) (T : Tri2) (hT : T ∈ mesh)
    (x : Vec2) : cellAffine hmesh barriers u T hT x =
      ∑ k : Fin 3, u (cornerNode hmesh barriers ⟨(T, k), hT⟩) * barycentricCoord T k x := by
  rw [cellAffine_def, fin3_affineMap_sum_apply]; simp

@[grind =] theorem cellAffine_apply_vertex (u : ExtendedNode hmesh barriers → ℝ)
    (T : Tri2) (hT : T ∈ mesh) (k : Fin 3) :
    cellAffine hmesh barriers u T hT (T.points k) =
      u (cornerNode hmesh barriers ⟨(T, k), hT⟩) := by
  simp [barycentricCoord_apply_vertex]

@[simp] theorem cellAffine_zero (T : Tri2) (hT : T ∈ mesh) :
    cellAffine hmesh barriers 0 T hT = 0 := by ext x; simp

@[simp] theorem cellAffine_add (u v : ExtendedNode hmesh barriers → ℝ)
    (T : Tri2) (hT : T ∈ mesh) :
    cellAffine hmesh barriers (u + v) T hT =
      cellAffine hmesh barriers u T hT + cellAffine hmesh barriers v T hT := by
  ext x; simp [add_mul, Finset.sum_add_distrib]

@[simp] theorem cellAffine_smul (c : ℝ) (u : ExtendedNode hmesh barriers → ℝ)
    (T : Tri2) (hT : T ∈ mesh) :
    cellAffine hmesh barriers (c • u) T hT = c • cellAffine hmesh barriers u T hT := by
  ext x; simp [mul_assoc, Finset.mul_sum]

@[simp] theorem cellAffine_const (c : ℝ) (T : Tri2) (hT : T ∈ mesh) :
    cellAffine hmesh barriers (fun _ ↦ c) T hT = AffineMap.const ℝ Vec2 c := by
  ext x; simp [← Finset.mul_sum, sum_barycentricCoord]

/-- `cellAffine` is constant equal to `c` on `T` iff all three corner nodal values equal `c`. -/
theorem cellAffine_eq_const_iff (u : ExtendedNode hmesh barriers → ℝ)
    (T : Tri2) (hT : T ∈ mesh) (c : ℝ) :
    cellAffine hmesh barriers u T hT = AffineMap.const ℝ Vec2 c ↔
      ∀ k : Fin 3, u (cornerNode hmesh barriers ⟨(T, k), hT⟩) = c :=
  ⟨fun h k ↦ by simpa using congrArg (fun a : Vec2 →ᵃ[ℝ] ℝ ↦ a (T.points k)) h,
   fun h ↦ by ext x; simp [h, ← Finset.mul_sum, sum_barycentricCoord]⟩

/-- Evaluation of `cellAffine` along the parametrized edge opposite face `f`. -/
theorem cellAffine_edgeParam (u : ExtendedNode hmesh barriers → ℝ)
    (T : Tri2) (hT : T ∈ mesh) (f : Fin 3) (t : ℝ) :
    cellAffine hmesh barriers u T hT (edgeParam T f t) =
      (1 - t) * u (cornerNode hmesh barriers ⟨(T, startIdx f), hT⟩) +
        t * u (cornerNode hmesh barriers ⟨(T, endIdx f), hT⟩) := by
  rw [apply_edgeParam, ← points_startIdx, ← points_endIdx,
    cellAffine_apply_vertex, cellAffine_apply_vertex]

/-- Constant gradient on triangle `T` of `cellAffine`. -/
def cellGrad (u : ExtendedNode hmesh barriers → ℝ) (T : Tri2) (hT : T ∈ mesh) : Vec2 :=
  affineGrad (cellAffine hmesh barriers u T hT)

theorem cellGrad_def (u : ExtendedNode hmesh barriers → ℝ) (T : Tri2) (hT : T ∈ mesh) :
    cellGrad hmesh barriers u T hT = affineGrad (cellAffine hmesh barriers u T hT) := by rfl

/-- Expansion of `cellGrad` as a linear combination of the three barycentric gradients on `T`. -/
theorem cellGrad_eq_sum (u : ExtendedNode hmesh barriers → ℝ) (T : Tri2) (hT : T ∈ mesh) :
    cellGrad hmesh barriers u T hT =
      ∑ k : Fin 3, u (cornerNode hmesh barriers ⟨(T, k), hT⟩) •
        affineGrad (barycentricCoord T k) := by
  simp [cellGrad_def, cellAffine_def, affineGrad_sum, affineGrad_smul]

@[simp] theorem cellGrad_zero (T : Tri2) (hT : T ∈ mesh) :
    cellGrad hmesh barriers 0 T hT = 0 := by simp [cellGrad_def, affineGrad_zero]

@[simp] theorem cellGrad_add (u v : ExtendedNode hmesh barriers → ℝ) (T : Tri2) (hT : T ∈ mesh) :
    cellGrad hmesh barriers (u + v) T hT =
      cellGrad hmesh barriers u T hT + cellGrad hmesh barriers v T hT := by
  simp [cellGrad_def, affineGrad_add]

@[simp] theorem cellGrad_smul (c : ℝ) (u : ExtendedNode hmesh barriers → ℝ)
    (T : Tri2) (hT : T ∈ mesh) :
    cellGrad hmesh barriers (c • u) T hT = c • cellGrad hmesh barriers u T hT := by
  simp [cellGrad_def, affineGrad_smul]

@[simp] theorem cellGrad_const (c : ℝ) (T : Tri2) (hT : T ∈ mesh) :
    cellGrad hmesh barriers (fun _ ↦ c) T hT = 0 := by simp [cellGrad_def, affineGrad_const]

/-- The cellwise gradient on `T` vanishes iff `u` takes a common constant value on all three
corners of `T`. -/
theorem cellGrad_eq_zero_iff_const_corners (u : ExtendedNode hmesh barriers → ℝ)
    (T : Tri2) (hT : T ∈ mesh) : cellGrad hmesh barriers u T hT = 0 ↔
      ∃ c : ℝ, ∀ k : Fin 3, u (cornerNode hmesh barriers ⟨(T, k), hT⟩) = c := by
  refine ⟨fun h ↦ ⟨u (cornerNode hmesh barriers ⟨(T, 0), hT⟩), fun k ↦ ?_⟩, fun ⟨c, hc⟩ ↦ by
    rw [cellGrad_def, (cellAffine_eq_const_iff hmesh barriers u T hT c).mpr hc, affineGrad_const]⟩
  have hsub := inner_affineGrad_sub (cellAffine hmesh barriers u T hT) (T.points 0) (T.points k)
  rw [← cellGrad_def, h, inner_zero_left,
    cellAffine_apply_vertex, cellAffine_apply_vertex] at hsub
  linarith

/-- Kronecker-delta nodal vector for an extended dual node `i`. -/
def lagrangeBasisVec (i : ExtendedNode hmesh barriers) : ExtendedNode hmesh barriers → ℝ :=
  fun j ↦ if j = i then 1 else 0

theorem lagrangeBasisVec_def (i : ExtendedNode hmesh barriers) :
    lagrangeBasisVec hmesh barriers i = fun j ↦ if j = i then 1 else 0 := by rfl

@[simp, grind =] theorem lagrangeBasisVec_apply (i j : ExtendedNode hmesh barriers) :
    lagrangeBasisVec hmesh barriers i j = if j = i then 1 else 0 := by rfl

/-- On a triangle containing corner `k` belonging to node `i`, the Lagrange basis function agrees
with the barycentric coordinate `barycentricCoord T k`. -/
theorem cellAffine_lagrangeBasisVec_of_mem {i : ExtendedNode hmesh barriers}
    {T : Tri2} {hT : T ∈ mesh} {k : Fin 3} (hk : cornerNode hmesh barriers ⟨(T, k), hT⟩ = i) :
    cellAffine hmesh barriers (lagrangeBasisVec hmesh barriers i) T hT =
      barycentricCoord T k := by
  ext x; rw [cellAffine_apply]
  refine (Finset.sum_eq_single k (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ k)).elim)).trans
    (by simp [hk])
  have hne : cornerNode hmesh barriers ⟨(T, j), hT⟩ ≠ i := fun heq ↦
    hj (cornerNode_inj_on_triangle hmesh barriers hT (heq.trans hk.symm))
  simp [hne]

/-- On a triangle having no corner belonging to node `i`, the Lagrange basis function vanishes. -/
theorem cellAffine_lagrangeBasisVec_of_notMem {i : ExtendedNode hmesh barriers}
    {T : Tri2} {hT : T ∈ mesh} (h : ∀ k : Fin 3, cornerNode hmesh barriers ⟨(T, k), hT⟩ ≠ i) :
    cellAffine hmesh barriers (lagrangeBasisVec hmesh barriers i) T hT = 0 := by ext x; simp [h]

/-- General formula for the cellwise gradient of a Lagrange basis vector on `T`. -/
theorem cellGrad_lagrangeBasisVec (i : ExtendedNode hmesh barriers) (T : Tri2) (hT : T ∈ mesh) :
    cellGrad hmesh barriers (lagrangeBasisVec hmesh barriers i) T hT =
      ∑ k : Fin 3, (if cornerNode hmesh barriers ⟨(T, k), hT⟩ = i then (1 : ℝ) else 0) •
        affineGrad (barycentricCoord T k) := by simp [cellGrad_eq_sum]

/-- On a triangle containing corner `k` of node `i`, the Lagrange basis gradient equals
`∇λ_k`. -/
theorem cellGrad_lagrangeBasisVec_of_mem {i : ExtendedNode hmesh barriers}
    {T : Tri2} {hT : T ∈ mesh} {k : Fin 3} (hk : cornerNode hmesh barriers ⟨(T, k), hT⟩ = i) :
    cellGrad hmesh barriers (lagrangeBasisVec hmesh barriers i) T hT =
      affineGrad (barycentricCoord T k) := by
  rw [cellGrad_def, cellAffine_lagrangeBasisVec_of_mem hmesh barriers hk]

/-- On a triangle having no corner of node `i`, the Lagrange basis gradient vanishes. -/
theorem cellGrad_lagrangeBasisVec_of_notMem {i : ExtendedNode hmesh barriers}
    {T : Tri2} {hT : T ∈ mesh} (h : ∀ k : Fin 3, cornerNode hmesh barriers ⟨(T, k), hT⟩ ≠ i) :
    cellGrad hmesh barriers (lagrangeBasisVec hmesh barriers i) T hT = 0 := by
  rw [cellGrad_def, cellAffine_lagrangeBasisVec_of_notMem hmesh barriers h, affineGrad_zero]

/-- Partition of unity for the nodal Kronecker-delta basis vectors. -/
theorem sum_lagrangeBasisVec_eq_one :
    (∑ i : ExtendedNode hmesh barriers, lagrangeBasisVec hmesh barriers i) = fun _ ↦ 1 := by
  ext j; simp [lagrangeBasisVec_apply]

/-- Expansion of any nodal vector in the Kronecker-delta Lagrange basis. -/
theorem eq_sum_smul_lagrangeBasisVec (u : ExtendedNode hmesh barriers → ℝ) :
    u = ∑ i : ExtendedNode hmesh barriers, u i • lagrangeBasisVec hmesh barriers i := by
  ext j; simp [lagrangeBasisVec_apply]

end MeshContext

end Papers.arxiv_2404_18338

end
