module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateja Grašič, Chris Mouron, Andrej
   Taranenko, "The strong vertex span of trees", arXiv:2412.03266 (v1),
   https://arxiv.org/abs/2412.03266v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import Papers.arxiv_2412_03266.Defs

import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Rooted Subtree Heights, Tree Centers, and Section 3 Structure Lemmas

Formalization of the rooted-tree preliminaries, tree center properties, and structural lemmas from
Section 3 of Grašič, Mouron, and Taranenko (`arXiv:2412.03266v1`), under standard Lean axioms.

## Main declarations

- **Rooted subtree height & deleted-component / sector dictionary**: `subtreeHeight`,
  `subtreeHeight_def`, `dist_le_subtreeHeight`, `exists_mem_sector_dist_eq_subtreeHeight`,
  `subtreeHeight_eq_zero_of_children_empty`, `childDeletedComp`, `childDeletedComp_def`,
  `parentDeletedComp`, `parentDeletedComp_def`, `verts_childDeletedComp`,
  `verts_parentDeletedComp`, `reach_childDeletedComp`, `childDeletedComp_injective`,
  `childDeletedComp_ne_parentDeletedComp`, `eq_childDeletedComp_of_root`,
  `eq_parentDeletedComp_or_exists_childDeletedComp`, `subtreeHeight_eq_sSup_children`,
  `subtreeHeight_eq_finset_sup_children`, `subtreeHeight_eq_finset_sup_childrenFinset`.
- **Diametral eccentricity & Jordan's center theorem**: `toNat_eccent_eq_max_dist_of_dist_eq_diam`,
  `toNat_radius_eq_diam_add_one_div_two`, `center_eq_singleton_of_diam_even`,
  `center_eq_pair_of_diam_odd`, `ncard_center_eq_one_or_two`, `exists_adj_of_ncard_center_eq_two`.
- **Maximum triod-size path & central-root reach classification**: `exists_isPath_triodMaxSet`,
  `nthCompReach_one_eq_toNat_eccent`, `exists_deletedComp_reach_eq_toNat_eccent`,
  `reach_lt_toNat_radius_of_ne_parentDeletedComp`, `toNat_radius_le_reach_parentDeletedComp`,
  `reach_parentDeletedComp_eq_toNat_eccent`, `reach_parentDeletedComp_eq_nthCompReach_one`,
  `reach_eq_nthCompReach_one_iff_eq_parentDeletedComp`, `sortedChildReaches`,
  `sortedChildReaches_def`, `sortedCompReaches_root`, `sortedCompReaches_of_mem_center_ne`,
  `subtreeHeight_root_eq_nthCompReach_one`, `subtreeHeight_eq_nthCompReach`,
  `subtreeHeight_eq_nthCompReach_two_of_ne`, `subtreeHeight_center_eq_nthCompReach_one`,
  `subtreeHeight_center_eq_toNat_radius`, `triodSizeVertex_root_eq_getD`,
  `triodSizeVertex_ne_center_eq_getD`, `starGraph_four_center_and_height_witness`,
  `pathGraph_four_bicentral_witness`.

## Source correspondence

- Section 3 preliminaries on rooted subtree heights: `subtreeHeight`, `verts_childDeletedComp`,
  `verts_parentDeletedComp`, `reach_childDeletedComp`, `subtreeHeight_eq_finset_sup_children`.
- Section 3 preliminaries on tree centers: `toNat_eccent_eq_max_dist_of_dist_eq_diam`,
  `toNat_radius_eq_diam_add_one_div_two`, `ncard_center_eq_one_or_two`,
  `exists_adj_of_ncard_center_eq_two`.
- `\label{lem:centersOnPath}`: `exists_isPath_triodMaxSet`.
- `\label{lemma:c1-ecc}`: `nthCompReach_one_eq_toNat_eccent`,
  `exists_deletedComp_reach_eq_toNat_eccent`.
- `\label{lem:C1isAbove}`: `reach_lt_toNat_radius_of_ne_parentDeletedComp`,
  `toNat_radius_le_reach_parentDeletedComp`, `reach_parentDeletedComp_eq_toNat_eccent`,
  `reach_parentDeletedComp_eq_nthCompReach_one`,
  `reach_eq_nthCompReach_one_iff_eq_parentDeletedComp`.
- `\label{lem:C2equalsHeight}`: `subtreeHeight_eq_nthCompReach`,
  `subtreeHeight_eq_nthCompReach_two_of_ne`, `subtreeHeight_center_eq_nthCompReach_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_03266

open scoped SimpleGraph

/-! ### 1. Rooted Subtree Height and Deleted-Component / Sector Dictionary -/

section RootedSubtreeDictionary

variable {V : Type*}

/-- The height of the rooted subtree below `u` in `(T, r)`, defined as the supremum of
`T.dist u v` over all vertices `v` in `hT.sector r u`. -/
noncomputable def subtreeHeight {T : SimpleGraph V} (hT : T.IsTree) (r u : V) : ℕ :=
  sSup ((T.dist u) '' hT.sector r u)

/-- Definitional characterization of `subtreeHeight`. -/
theorem subtreeHeight_def {T : SimpleGraph V} (hT : T.IsTree) (r u : V) :
    subtreeHeight hT r u = sSup ((T.dist u) '' hT.sector r u) := rfl

/-- Every vertex in `hT.sector r u` lies at distance at most `subtreeHeight hT r u` from `u`. -/
theorem dist_le_subtreeHeight [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (hv : v ∈ hT.sector r u) : T.dist u v ≤ subtreeHeight hT r u :=
  le_csSup (Set.toFinite _).bddAbove ⟨v, hv, rfl⟩

/-- On a finite tree, `subtreeHeight hT r u` is attained by some vertex in `hT.sector r u`. -/
theorem exists_mem_sector_dist_eq_subtreeHeight [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (r u : V) : ∃ v ∈ hT.sector r u, T.dist u v = subtreeHeight hT r u := by
  have hne : ((T.dist u) '' hT.sector r u).Nonempty := ⟨0, u, hT.self_mem_sector r u, by simp⟩
  exact Nat.sSup_mem hne (Set.toFinite _).bddAbove

/-- If `u` has no children in `(T, r)`, then `subtreeHeight hT r u = 0`. -/
theorem subtreeHeight_eq_zero_of_children_empty {T : SimpleGraph V} (hT : T.IsTree) {r u : V}
    (h : hT.children r u = ∅) : subtreeHeight hT r u = 0 := by
  rw [subtreeHeight_def, hT.sector_eq_insert_biUnion_children, h]
  simp

/-- The deleted component of `T - {v}` corresponding to a child `u` of `v` in `(T, r)`. -/
noncomputable def childDeletedComp {T : SimpleGraph V} (hT : T.IsTree) {r v u : V}
    (hu : hT.IsChild r v u) : DeletedComponent T v :=
  treeNeighborEquivDeletedComponent hT v ⟨u, (T.mem_neighborSet v u).mpr hu.adj⟩

/-- Definitional characterization of `childDeletedComp`. -/
theorem childDeletedComp_def {T : SimpleGraph V} (hT : T.IsTree) {r v u : V}
    (hu : hT.IsChild r v u) :
    childDeletedComp hT hu =
      treeNeighborEquivDeletedComponent hT v ⟨u, (T.mem_neighborSet v u).mpr hu.adj⟩ := rfl

/-- `childDeletedComp hT hu` equals `deletedCompOf` at `u`. -/
theorem childDeletedComp_eq_deletedCompOf {T : SimpleGraph V} (hT : T.IsTree) {r v u : V}
    (hu : hT.IsChild r v u) :
    childDeletedComp hT hu = deletedCompOf (G := T) hu.ne.symm := by
  rw [childDeletedComp_def, treeNeighborEquivDeletedComponent_apply]

/-- The border vertex of `childDeletedComp hT hu` is `u`. -/
theorem borderVertex_childDeletedComp {T : SimpleGraph V} (hT : T.IsTree) {r v u : V}
    (hu : hT.IsChild r v u) : (childDeletedComp hT hu).borderVertex hT = u := by
  rw [DeletedComponent.borderVertex_def, childDeletedComp_def,
    (treeNeighborEquivDeletedComponent hT v).symm_apply_apply]

/-- The deleted component of `T - {v}` containing the parent of a non-root vertex `v` in
`(T, r)`. -/
noncomputable def parentDeletedComp {T : SimpleGraph V} (hT : T.IsTree) {r v : V}
    (hv : v ≠ r) : DeletedComponent T v :=
  treeNeighborEquivDeletedComponent hT v
    ⟨hT.treeParent r v, (T.mem_neighborSet v _).mpr (hT.adj_treeParent hv).symm⟩

/-- Definitional characterization of `parentDeletedComp`. -/
theorem parentDeletedComp_def {T : SimpleGraph V} (hT : T.IsTree) {r v : V} (hv : v ≠ r) :
    parentDeletedComp hT hv =
      treeNeighborEquivDeletedComponent hT v
        ⟨hT.treeParent r v, (T.mem_neighborSet v _).mpr (hT.adj_treeParent hv).symm⟩ := rfl

/-- `parentDeletedComp hT hv` equals `deletedCompOf` at `hT.treeParent r v`. -/
theorem parentDeletedComp_eq_deletedCompOf {T : SimpleGraph V} (hT : T.IsTree) {r v : V}
    (hv : v ≠ r) :
    parentDeletedComp hT hv = deletedCompOf (G := T) (hT.adj_treeParent hv).ne := by
  rw [parentDeletedComp_def, treeNeighborEquivDeletedComponent_apply]

/-- The border vertex of `parentDeletedComp hT hv` is `hT.treeParent r v`. -/
theorem borderVertex_parentDeletedComp {T : SimpleGraph V} (hT : T.IsTree) {r v : V}
    (hv : v ≠ r) : (parentDeletedComp hT hv).borderVertex hT = hT.treeParent r v := by
  rw [DeletedComponent.borderVertex_def, parentDeletedComp_def,
    (treeNeighborEquivDeletedComponent hT v).symm_apply_apply]

/-- In a rooted tree `(T, r)`, the vertex set of `childDeletedComp hT hu` equals `hT.sector r u`. -/
theorem verts_childDeletedComp {T : SimpleGraph V} (hT : T.IsTree) {r v u : V}
    (hu : hT.IsChild r v u) : (childDeletedComp hT hu).verts = hT.sector r u := by
  ext x
  let C : DeletedComponent T v := childDeletedComp hT hu
  have hr_not : r ∉ C.verts := by
    intro hr
    have hrv : r ≠ v := C.ne_of_mem_verts hr
    have heq : deletedCompOf (G := T) hrv = deletedCompOf (G := T) hu.ne.symm := by
      rw [C.deletedCompOf_eq_of_mem_verts hr hrv, ← childDeletedComp_eq_deletedCompOf hT hu]
    have hnot : v ∉ (hT.uniquePath r u).support :=
      (mem_uniquePath_support_iff_deletedCompOf_ne hT hrv hu.ne.symm).not.mpr (not_not.mpr heq)
    exact hnot hu.isAncestor
  constructor
  · intro hx
    have hbor := C.borderVertex_mem_uniquePath_support_of_notMem hT hx hr_not
    rw [borderVertex_childDeletedComp hT hu, ← hT.uniquePath_reverse r x,
      SimpleGraph.Walk.support_reverse, List.mem_reverse] at hbor
    exact hT.mem_sector_iff.mpr ((hT.isAncestor_def r u x).mpr hbor)
  · intro hx
    have hxu : T.dist r u + T.dist u x = T.dist r x :=
      hT.isAncestor_iff_dist_add_dist_eq.mp (hT.mem_sector_iff.mp hx)
    have hvu : T.dist r v + T.dist v u = T.dist r u :=
      hT.isAncestor_iff_dist_add_dist_eq.mp hu.isAncestor
    have hv_not : v ∉ (hT.uniquePath x u).support := by
      intro hv_mem
      rw [← hT.uniquePath_reverse u x, SimpleGraph.Walk.support_reverse,
        List.mem_reverse] at hv_mem
      have huvx : T.dist u v + T.dist v x = T.dist u x :=
        hT.dist_add_dist_eq_of_mem_uniquePath_support hv_mem
      have htri : T.dist r x ≤ T.dist r v + T.dist v x := hT.connected.dist_triangle
      have h1 : T.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hu.adj
      have h2 : T.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hu.adj.symm
      omega
    have hxv : x ≠ v := by
      rintro rfl
      exact hv_not (hT.uniquePath x u).start_mem_support
    refine C.mem_verts_iff.mpr ⟨hxv, ?_⟩
    dsimp [C]
    rw [childDeletedComp_eq_deletedCompOf hT hu]
    exact not_not.mp
      ((mem_uniquePath_support_iff_deletedCompOf_ne hT hxv hu.ne.symm).not.mp hv_not)

/-- The root `r` belongs to the parent deleted component of every non-root vertex `v`. -/
theorem root_mem_verts_parentDeletedComp {T : SimpleGraph V} (hT : T.IsTree) {r v : V}
    (hv : v ≠ r) : r ∈ (parentDeletedComp hT hv).verts := by
  have hv_not : v ∉ (hT.uniquePath r (hT.treeParent r v)).support := by
    intro hmem
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hmem
    have hlen := hT.vertexLength_treeParent_add_one hv
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlen
    omega
  refine (parentDeletedComp hT hv).mem_verts_iff.mpr ⟨hv.symm, ?_⟩
  rw [parentDeletedComp_eq_deletedCompOf hT hv]
  exact not_not.mp ((mem_uniquePath_support_iff_deletedCompOf_ne hT hv.symm
    (hT.adj_treeParent hv).ne).not.mp hv_not)

/-- `parentDeletedComp hT hv` equals `deletedCompOf` at the root `r`. -/
theorem parentDeletedComp_eq_deletedCompOf_root {T : SimpleGraph V} (hT : T.IsTree) {r v : V}
    (hv : v ≠ r) : parentDeletedComp hT hv = deletedCompOf (G := T) hv.symm :=
  ((parentDeletedComp hT hv).deletedCompOf_eq_of_mem_verts
    (root_mem_verts_parentDeletedComp hT hv) hv.symm).symm

/-- In a rooted tree `(T, r)`, the vertex set of `parentDeletedComp hT hv` equals
`(hT.sector r v)ᶜ`. -/
theorem verts_parentDeletedComp {T : SimpleGraph V} (hT : T.IsTree) {r v : V} (hv : v ≠ r) :
    (parentDeletedComp hT hv).verts = (hT.sector r v)ᶜ := by
  let P := parentDeletedComp hT hv
  have hrP : r ∈ P.verts := root_mem_verts_parentDeletedComp hT hv
  ext x
  simp only [Set.mem_compl_iff, hT.mem_sector_iff, hT.isAncestor_def]
  constructor
  · intro hxP hv_mem
    exact P.notMem_verts_self (P.mem_verts_of_mem_uniquePath_support hT hrP hxP hv_mem)
  · intro hv_not
    have hxv : x ≠ v := by
      rintro rfl
      exact hv_not (hT.uniquePath r x).end_mem_support
    refine P.mem_verts_iff.mpr ⟨hxv, ?_⟩
    dsimp [P]
    rw [parentDeletedComp_eq_deletedCompOf_root hT hv]
    exact not_not.mp ((mem_uniquePath_support_iff_deletedCompOf_ne hT hxv hv.symm).not.mp
      fun hmem ↦ hv_not (by
        rw [← hT.uniquePath_reverse r x, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
        exact hmem))

/-- The map `u ↦ childDeletedComp hT hu` is injective on children of `v`. -/
theorem childDeletedComp_injective {T : SimpleGraph V} (hT : T.IsTree) {r v u₁ u₂ : V}
    (hu₁ : hT.IsChild r v u₁) (hu₂ : hT.IsChild r v u₂)
    (heq : childDeletedComp hT hu₁ = childDeletedComp hT hu₂) : u₁ = u₂ := by
  have h1 := borderVertex_childDeletedComp hT hu₁
  have h2 := borderVertex_childDeletedComp hT hu₂
  rw [heq] at h1
  exact h1.symm.trans h2

/-- A child deleted component never equals the parent deleted component. -/
theorem childDeletedComp_ne_parentDeletedComp {T : SimpleGraph V} (hT : T.IsTree) {r v u : V}
    (hv : v ≠ r) (hu : hT.IsChild r v u) :
    childDeletedComp hT hu ≠ parentDeletedComp hT hv := by
  intro heq
  have hu1 : u ∈ (childDeletedComp hT hu).verts := by
    rw [verts_childDeletedComp]
    exact hT.self_mem_sector r u
  have hu2 : u ∈ (parentDeletedComp hT hv).verts := heq ▸ hu1
  rw [verts_parentDeletedComp] at hu2
  exact hu2 (hT.mem_sector_iff.mpr hu.isAncestor)

/-- At the root `r`, every deleted component of `T - {r}` is a child deleted component for a unique
child `u` of `r`. -/
theorem eq_childDeletedComp_of_root {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (C : DeletedComponent T r) : ∃! u : V, ∃ hu : hT.IsChild r r u, C = childDeletedComp hT hu := by
  let x := (treeNeighborEquivDeletedComponent hT r).symm C
  have hadj : T.Adj r x.1 := (T.mem_neighborSet r x.1).mp x.2
  have hchild : hT.IsChild r r x.1 := (hT.isChild_def r r x.1).mpr ⟨hadj, hT.isAncestor_root r x.1⟩
  have hC : C = childDeletedComp hT hchild := by
    rw [childDeletedComp_def]
    exact ((treeNeighborEquivDeletedComponent hT r).apply_symm_apply C).symm
  refine ⟨x.1, ⟨hchild, hC⟩, ?_⟩
  rintro u ⟨hu, hCu⟩
  exact (childDeletedComp_injective hT hu hchild (hCu.symm.trans hC))

/-- At any non-root vertex `v ≠ r`, every deleted component of `T - {v}` is either
`parentDeletedComp hT hv` or `childDeletedComp hT hu` for a unique child `u` of `v`. -/
theorem eq_parentDeletedComp_or_exists_childDeletedComp {T : SimpleGraph V} (hT : T.IsTree)
    {r v : V} (hv : v ≠ r) (C : DeletedComponent T v) :
    C = parentDeletedComp hT hv ∨ ∃ u : V, ∃ hu : hT.IsChild r v u, C = childDeletedComp hT hu := by
  let x := (treeNeighborEquivDeletedComponent hT v).symm C
  have hadj : T.Adj v x.1 := (T.mem_neighborSet v x.1).mp x.2
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hchild | hpar
  · exact Or.inr ⟨x.1, hchild, by
      rw [childDeletedComp_def]
      exact ((treeNeighborEquivDeletedComponent hT v).apply_symm_apply C).symm⟩
  · left
    have hpar_eq : hT.treeParent r v = x.1 := (hT.treeParent_eq_iff hv).mpr hpar
    have hx_eq : x = ⟨hT.treeParent r v, (T.mem_neighborSet v _).mpr (hT.adj_treeParent hv).symm⟩ :=
      Subtype.ext hpar_eq.symm
    rw [parentDeletedComp_def, ← hx_eq]
    exact ((treeNeighborEquivDeletedComponent hT v).apply_symm_apply C).symm

/-- Distance from a parent `v` to any vertex `x` in a child sector `hT.sector r u` equals
`T.dist u x + 1`. -/
theorem dist_eq_dist_add_one_of_mem_sector {T : SimpleGraph V} (hT : T.IsTree) {r v u x : V}
    (hu : hT.IsChild r v u) (hx : x ∈ hT.sector r u) :
    T.dist v x = T.dist u x + 1 := by
  have hrux : T.dist r u + T.dist u x = T.dist r x :=
    hT.isAncestor_iff_dist_add_dist_eq.mp (hT.mem_sector_iff.mp hx)
  have hrvu : T.dist r v + T.dist v u = T.dist r u :=
    hT.isAncestor_iff_dist_add_dist_eq.mp hu.isAncestor
  have hrvx : T.dist r v + T.dist v x = T.dist r x :=
    hT.isAncestor_iff_dist_add_dist_eq.mp
      (hT.isAncestor_trans hu.isAncestor (hT.mem_sector_iff.mp hx))
  have hvu1 : T.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hu.adj
  omega

/-- On a finite tree, the reach of `childDeletedComp hT hu` equals `subtreeHeight hT r u + 1`. -/
theorem reach_childDeletedComp [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {r v u : V}
    (hu : hT.IsChild r v u) : (childDeletedComp hT hu).reach = subtreeHeight hT r u + 1 := by
  let C := childDeletedComp hT hu
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hxC, hdist⟩ := C.exists_mem_verts_dist_eq_reach hT.connected
    have hx_sec : x ∈ hT.sector r u := (verts_childDeletedComp hT hu) ▸ hxC
    rw [← hdist, dist_eq_dist_add_one_of_mem_sector hT hu hx_sec]
    exact Nat.add_le_add_right (dist_le_subtreeHeight hT hx_sec) 1
  · obtain ⟨x, hx_sec, hdist⟩ := exists_mem_sector_dist_eq_subtreeHeight hT r u
    have hxC : x ∈ C.verts := (verts_childDeletedComp hT hu).symm ▸ hx_sec
    rw [← hdist, ← dist_eq_dist_add_one_of_mem_sector hT hu hx_sec]
    exact C.dist_le_reach_of_mem_verts hT.connected hxC

/-- Recursive `sSup` recurrence for `subtreeHeight` over children of `v` in `(T, r)`. -/
theorem subtreeHeight_eq_sSup_children [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (r v : V) :
    subtreeHeight hT r v = sSup ((fun u ↦ subtreeHeight hT r u + 1) '' hT.children r v) := by
  by_cases hch : hT.children r v = ∅
  · rw [subtreeHeight_eq_zero_of_children_empty hT hch, hch]
    simp
  · obtain ⟨u₀, hu₀⟩ := Set.nonempty_iff_ne_empty.mpr hch
    have hne : ((fun u ↦ subtreeHeight hT r u + 1) '' hT.children r v).Nonempty :=
      ⟨subtreeHeight hT r u₀ + 1, u₀, hu₀, rfl⟩
    have hbdd : BddAbove ((fun u ↦ subtreeHeight hT r u + 1) '' hT.children r v) :=
      (Set.toFinite _).bddAbove
    refine le_antisymm ?_ (csSup_le hne ?_)
    · obtain ⟨x, hx_sec, hdist⟩ := exists_mem_sector_dist_eq_subtreeHeight hT r v
      by_cases hxv : x = v
      · calc subtreeHeight hT r v = T.dist v x := hdist.symm
          _ = 0 := by subst hxv; simp
          _ ≤ subtreeHeight hT r u₀ + 1 := Nat.zero_le _
          _ ≤ sSup ((fun u ↦ subtreeHeight hT r u + 1) '' hT.children r v) :=
            le_csSup hbdd ⟨u₀, hu₀, rfl⟩
      · obtain ⟨u, ⟨hu, hxu⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hx_sec, hxv⟩
        rw [← hdist, dist_eq_dist_add_one_of_mem_sector hT hu hxu]
        exact (Nat.add_le_add_right (dist_le_subtreeHeight hT hxu) 1).trans
          (le_csSup hbdd ⟨u, (hT.mem_children_iff).mpr hu, rfl⟩)
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨x, hx_sec, hdist⟩ := exists_mem_sector_dist_eq_subtreeHeight hT r u
      have hx_v : x ∈ hT.sector r v :=
        hT.mem_sector_iff.mpr (hT.isAncestor_trans hu.isAncestor (hT.mem_sector_iff.mp hx_sec))
      dsimp only
      rw [← hdist, ← dist_eq_dist_add_one_of_mem_sector hT hu hx_sec]
      exact dist_le_subtreeHeight hT hx_v

/-- Recursive `Finset.sup` recurrence for `subtreeHeight` over children of `v` in `(T, r)`. -/
theorem subtreeHeight_eq_finset_sup_children [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (r v : V) :
    subtreeHeight hT r v =
      (Set.toFinite (hT.children r v)).toFinset.sup (fun u ↦ subtreeHeight hT r u + 1) := by
  set S : Finset V := (Set.toFinite (hT.children r v)).toFinset
  have hS : (S : Set V) = hT.children r v := Set.Finite.coe_toFinset _
  rw [subtreeHeight_eq_sSup_children hT r v]
  rcases S.eq_empty_or_nonempty with h0 | hne
  · have hch : hT.children r v = ∅ := by rw [← hS, h0, Finset.coe_empty]
    rw [h0, hch]
    simp
  · refine le_antisymm (csSup_le ?_ ?_) (Finset.sup_le ?_)
    · obtain ⟨u, hu⟩ := hne
      exact ⟨subtreeHeight hT r u + 1, u, hS ▸ hu, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact Finset.le_sup (f := fun u ↦ subtreeHeight hT r u + 1)
        ((Set.Finite.mem_toFinset _).mpr hu)
    · intro u hu
      exact le_csSup (Set.toFinite _).bddAbove ⟨u, hS ▸ hu, rfl⟩

/-- Recursive `Finset.sup` recurrence for `subtreeHeight` using `IsTree.childrenFinset`. -/
theorem subtreeHeight_eq_finset_sup_childrenFinset [Finite V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (r v : V) :
    subtreeHeight hT r v =
      (hT.childrenFinset r v).sup (fun u ↦ subtreeHeight hT r u + 1) := by
  have hfin : (Set.toFinite (hT.children r v)).toFinset = hT.childrenFinset r v := by
    ext u
    simp only [Set.Finite.mem_toFinset, SimpleGraph.IsTree.mem_childrenFinset_iff,
      SimpleGraph.IsTree.mem_children_iff]
  rw [subtreeHeight_eq_finset_sup_children hT r v, hfin]

end RootedSubtreeDictionary

/-! ### 2. Diametral Eccentricity Formula and Jordan's Tree Center Theorem -/

section DiametralEccentricityAndCenter

variable {V : Type*}

/-- For any diametral pair `(a, b)` of a finite tree `T`, the eccentricity of every vertex `v`
equals `max (T.dist v a) (T.dist v b)`. -/
theorem toNat_eccent_eq_max_dist_of_dist_eq_diam [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {a b : V} (hab : T.dist a b = T.diam) (v : V) :
    (T.eccent v).toNat = max (T.dist v a) (T.dist v b) := by
  refine le_antisymm ?_ (max_le (hT.connected.dist_le_toNat_eccent v a)
    (hT.connected.dist_le_toNat_eccent v b))
  obtain ⟨w, hw⟩ := hT.connected.exists_dist_eq_toNat_eccent v
  have h4 := hT.dist_add_dist_le_max v w a b
  have hwb : T.dist w b ≤ T.diam := SimpleGraph.dist_le_diam hT.connected.ediam_ne_top
  have hwa : T.dist w a ≤ T.diam := SimpleGraph.dist_le_diam hT.connected.ediam_ne_top
  rw [hw, hab] at h4
  rcases le_max_iff.mp h4 with h1 | h2
  · exact le_trans (by rw [← hw]; omega : (T.eccent v).toNat ≤ T.dist v a) (le_max_left _ _)
  · exact le_trans (by rw [← hw]; omega : (T.eccent v).toNat ≤ T.dist v b) (le_max_right _ _)

private lemma dist_getVert_eq_index {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    {p : G.Walk u v} (hp : p.length = G.dist u v) {k : ℕ} (hk : k ≤ p.length) :
    G.dist u (p.getVert k) = k := by
  have h1 : G.dist u (p.getVert k) ≤ k := by
    have ht := SimpleGraph.dist_le (p.take k)
    rwa [SimpleGraph.Walk.take_length, min_eq_left hk] at ht
  have h2 : G.dist (p.getVert k) v ≤ p.length - k := by
    have hd := SimpleGraph.dist_le (p.drop k)
    rwa [SimpleGraph.Walk.drop_length] at hd
  have htri := hG.dist_triangle (u := u) (v := p.getVert k) (w := v)
  omega

private lemma mem_center_iff_toNat_eccent_eq [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {v : V} : v ∈ G.center ↔ (G.eccent v).toNat = G.radius.toNat := by
  rw [SimpleGraph.mem_center_iff]
  constructor
  · intro h
    exact congrArg ENat.toNat h
  · intro h
    have hv := hG.coe_toNat_eccent v
    have hr := hG.coe_toNat_radius
    rw [← hv, ← hr, h]

private lemma toNat_eccent_eq_nearest_add [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} (hab : T.dist a b = T.diam) (v : V) :
    (hT.nearestSubtreeVertex (hT.isSubtree_pathSubgraph a b) v).1 ∈
        (hT.uniquePath a b).support ∧
      T.dist a (hT.nearestSubtreeVertex (hT.isSubtree_pathSubgraph a b) v).1 ≤ T.diam ∧
      (T.eccent v).toNat =
        T.dist v (hT.nearestSubtreeVertex (hT.isSubtree_pathSubgraph a b) v).1 +
          max (T.dist a (hT.nearestSubtreeVertex (hT.isSubtree_pathSubgraph a b) v).1)
            (T.diam - T.dist a (hT.nearestSubtreeVertex (hT.isSubtree_pathSubgraph a b) v).1) := by
  set hH := hT.isSubtree_pathSubgraph a b
  set w := hT.nearestSubtreeVertex hH v
  have hw_supp : w.1 ∈ (hT.uniquePath a b).support := hT.mem_verts_pathSubgraph_iff.mp w.2
  have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_supp
  rw [hab] at hadd
  have hwa : T.dist v a = T.dist v w.1 + T.dist w.1 a :=
    hT.nearestSubtreeVertex_spec hH v ⟨a, hT.left_mem_verts_pathSubgraph a b⟩
  have hwb : T.dist v b = T.dist v w.1 + T.dist w.1 b :=
    hT.nearestSubtreeVertex_spec hH v ⟨b, hT.right_mem_verts_pathSubgraph a b⟩
  have hcomm : T.dist w.1 a = T.dist a w.1 := SimpleGraph.dist_comm
  refine ⟨hw_supp, by omega, ?_⟩
  rw [toNat_eccent_eq_max_dist_of_dist_eq_diam hT hab v, hwa, hwb, Nat.add_max_add_left, hcomm]
  congr 2
  omega

/-- On every finite tree, `T.radius.toNat = (T.diam + 1) / 2`. -/
theorem toNat_radius_eq_diam_add_one_div_two [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    T.radius.toNat = (T.diam + 1) / 2 := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨a, b, hab⟩ := T.exists_dist_eq_diam
  let p := hT.uniquePath a b
  have hp_len : p.length = T.diam := (hT.uniquePath_length_eq_dist a b).trans hab
  let u := p.getVert (T.diam / 2)
  have hu_supp : u ∈ p.support := SimpleGraph.Walk.getVert_mem_support p (T.diam / 2)
  have hdu : T.dist a u = T.diam / 2 :=
    dist_getVert_eq_index hT.connected (hp_len.trans hab.symm) (by omega)
  have hadd : T.dist a u + T.dist u b = T.diam :=
    (hT.dist_add_dist_eq_of_mem_uniquePath_support hu_supp).trans hab
  have hu_ecc : (T.eccent u).toNat = (T.diam + 1) / 2 := by
    rw [toNat_eccent_eq_max_dist_of_dist_eq_diam hT hab u, SimpleGraph.dist_comm (u := u) (v := a)]
    omega
  have hupper : T.radius.toNat ≤ (T.diam + 1) / 2 :=
    (hT.connected.toNat_radius_le_toNat_eccent u).trans_eq hu_ecc
  obtain ⟨c, -, hc_eq⟩ := hT.connected.exists_mem_center_toNat_eccent_eq
  obtain ⟨-, hdw, hc_ecc⟩ := toNat_eccent_eq_nearest_add hT hab c
  omega

/-- When a finite tree `T` has even diameter realized by `(a, b)`, its center is the singleton
midpoint of `hT.uniquePath a b`. -/
theorem center_eq_singleton_of_diam_even [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} (hab : T.dist a b = T.diam) (heven : T.diam % 2 = 0) :
    T.center = {(hT.uniquePath a b).getVert (T.diam / 2)} := by
  let p := hT.uniquePath a b
  have hp_len : p.length = T.diam := (hT.uniquePath_length_eq_dist a b).trans hab
  ext v
  rw [mem_center_iff_toNat_eccent_eq hT.connected, toNat_radius_eq_diam_add_one_div_two hT,
    Set.mem_singleton_iff]
  constructor
  · intro hv
    obtain ⟨hw_supp, hdw, hecc⟩ := toNat_eccent_eq_nearest_add hT hab v
    set w := (hT.nearestSubtreeVertex (hT.isSubtree_pathSubgraph a b) v).1
    have hvw0 : T.dist v w = 0 := by omega
    have haw : T.dist a w = T.diam / 2 := by omega
    have hveq : v = w := hT.connected.dist_eq_zero_iff.mp hvw0
    rw [hveq]
    obtain ⟨k, hk_eq, hk_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw_supp
    have hdk : T.dist a w = k := by
      rw [← hk_eq]
      exact dist_getVert_eq_index hT.connected (hp_len.trans hab.symm) hk_le
    rw [← hk_eq]
    congr 1
    omega
  · rintro rfl
    have hsupp : p.getVert (T.diam / 2) ∈ p.support :=
      SimpleGraph.Walk.getVert_mem_support p (T.diam / 2)
    have hd1 : T.dist a (p.getVert (T.diam / 2)) = T.diam / 2 :=
      dist_getVert_eq_index hT.connected (hp_len.trans hab.symm) (by omega)
    have hadd : T.dist a (p.getVert (T.diam / 2)) + T.dist (p.getVert (T.diam / 2)) b = T.diam :=
      (hT.dist_add_dist_eq_of_mem_uniquePath_support hsupp).trans hab
    dsimp only [p] at hd1 hadd
    rw [toNat_eccent_eq_max_dist_of_dist_eq_diam hT hab, SimpleGraph.dist_comm (v := a)]
    omega

/-- When a finite tree `T` has odd diameter realized by `(a, b)`, its center consists of the two
adjacent middle vertices of `hT.uniquePath a b`. -/
theorem center_eq_pair_of_diam_odd [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} (hab : T.dist a b = T.diam) (hodd : T.diam % 2 = 1) :
    T.Adj ((hT.uniquePath a b).getVert (T.diam / 2))
      ((hT.uniquePath a b).getVert (T.diam / 2 + 1)) ∧
    T.center = {(hT.uniquePath a b).getVert (T.diam / 2),
      (hT.uniquePath a b).getVert (T.diam / 2 + 1)} := by
  let p := hT.uniquePath a b
  have hp_len : p.length = T.diam := (hT.uniquePath_length_eq_dist a b).trans hab
  have hlt : T.diam / 2 < p.length := by omega
  have hadj : T.Adj (p.getVert (T.diam / 2)) (p.getVert (T.diam / 2 + 1)) :=
    (p.toSubgraph_adj_getVert hlt).adj_sub
  refine ⟨hadj, ?_⟩
  ext v
  rw [mem_center_iff_toNat_eccent_eq hT.connected, toNat_radius_eq_diam_add_one_div_two hT,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    obtain ⟨hw_supp, hdw, hecc⟩ := toNat_eccent_eq_nearest_add hT hab v
    set w := (hT.nearestSubtreeVertex (hT.isSubtree_pathSubgraph a b) v).1
    have hvw0 : T.dist v w = 0 := by omega
    have haw : T.dist a w = T.diam / 2 ∨ T.dist a w = T.diam / 2 + 1 := by omega
    have hveq : v = w := hT.connected.dist_eq_zero_iff.mp hvw0
    rw [hveq]
    obtain ⟨k, hk_eq, hk_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw_supp
    have hdk : T.dist a w = k := by
      rw [← hk_eq]
      exact dist_getVert_eq_index hT.connected (hp_len.trans hab.symm) hk_le
    rw [← hk_eq]
    rcases haw with h1 | h2
    · left; congr 1; omega
    · right; congr 1; omega
  · rintro (rfl | rfl)
    · have hsupp := SimpleGraph.Walk.getVert_mem_support p (T.diam / 2)
      have hd1 := dist_getVert_eq_index hT.connected (hp_len.trans hab.symm)
        (by omega : T.diam / 2 ≤ p.length)
      have hadd := (hT.dist_add_dist_eq_of_mem_uniquePath_support hsupp).trans hab
      dsimp only [p] at hd1 hadd
      rw [toNat_eccent_eq_max_dist_of_dist_eq_diam hT hab, SimpleGraph.dist_comm (v := a)]
      omega
    · have hsupp := SimpleGraph.Walk.getVert_mem_support p (T.diam / 2 + 1)
      have hd1 := dist_getVert_eq_index hT.connected (hp_len.trans hab.symm)
        (by omega : T.diam / 2 + 1 ≤ p.length)
      have hadd := (hT.dist_add_dist_eq_of_mem_uniquePath_support hsupp).trans hab
      dsimp only [p] at hd1 hadd
      rw [toNat_eccent_eq_max_dist_of_dist_eq_diam hT hab, SimpleGraph.dist_comm (v := a)]
      omega

/-- Jordan's tree center theorem: the center of every finite tree has cardinality `1` or `2`. -/
theorem ncard_center_eq_one_or_two [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    T.center.ncard = 1 ∨ T.center.ncard = 2 := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨a, b, hab⟩ := T.exists_dist_eq_diam
  rcases Nat.mod_two_eq_zero_or_one T.diam with heven | hodd
  · left
    rw [center_eq_singleton_of_diam_even hT hab heven, Set.ncard_singleton]
  · right
    obtain ⟨hadj, hpair⟩ := center_eq_pair_of_diam_odd hT hab hodd
    rw [hpair, Set.ncard_pair hadj.ne]

/-- If the center of a finite tree has cardinality `2`, then its two vertices are adjacent. -/
theorem exists_adj_of_ncard_center_eq_two [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hc : T.center.ncard = 2) : ∃ u v : V, T.Adj u v ∧ T.center = {u, v} := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨a, b, hab⟩ := T.exists_dist_eq_diam
  rcases Nat.mod_two_eq_zero_or_one T.diam with heven | hodd
  · rw [center_eq_singleton_of_diam_even hT hab heven, Set.ncard_singleton] at hc
    omega
  · obtain ⟨hadj, hpair⟩ := center_eq_pair_of_diam_odd hT hab hodd
    exact ⟨_, _, hadj, hpair⟩

end DiametralEccentricityAndCenter

/-! ### 3. Path-Collinearity of Maximum Triod-Size Vertices and Center Reaches -/

section SectionThreeLemmas

variable {V : Type*}

/-- Every vertex achieving the maximum triod size `triodSize T` lies on a single simple path in
`T`. -/
theorem exists_isPath_triodMaxSet [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ (u w : V) (p : T.Walk u w), p.IsPath ∧
      ∀ v : V, triodSizeVertex T v = triodSize T → v ∈ p.support := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have : Nonempty V := hT.connected.nonempty
  by_cases h0 : triodSize T = 0
  · obtain ⟨n, hn, ⟨e⟩⟩ := (triodSize_eq_zero_iff_isPathGraph hT).mp h0
    let u := e.symm ⟨0, hn⟩
    let w := e.symm ⟨n - 1, by omega⟩
    refine ⟨u, w, hT.uniquePath u w, hT.uniquePath_isPath u w, fun v _ ↦ ?_⟩
    have hdu : T.dist u v = (e v).val := by
      rw [← e.dist_eq u v]
      simp only [u, e.apply_symm_apply, SimpleGraph.dist_pathGraph_eq_natDist, Nat.dist]
      omega
    have hdw : T.dist v w = n - 1 - (e v).val := by
      rw [← e.dist_eq v w]
      simp only [w, e.apply_symm_apply, SimpleGraph.dist_pathGraph_eq_natDist, Nat.dist]
      omega
    have hduw : T.dist u w = n - 1 := by
      rw [← e.dist_eq u w]
      simp only [u, w, e.apply_symm_apply, SimpleGraph.dist_pathGraph_eq_natDist, Nat.dist]
      omega
    have hadd : T.dist u v + T.dist v w = T.dist u w := by
      have := (e v).isLt
      omega
    exact (hT.isAncestor_def u v w).mp (hT.isAncestor_iff_dist_add_dist_eq.mpr hadd)
  · have hpos : 1 ≤ triodSize T := Nat.one_le_iff_ne_zero.mpr h0
    let S : Finset V := Finset.univ.filter fun v ↦ triodSizeVertex T v = triodSize T
    obtain ⟨v₀, hv₀⟩ := exists_triodSizeVertex_eq_triodSize T
    have hSne : (S.product S).Nonempty :=
      ⟨(v₀, v₀), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩⟩
    obtain ⟨⟨a, b⟩, hab_mem, hab_max⟩ :=
      Finset.exists_max_image (S.product S) (fun q : V × V ↦ T.dist q.1 q.2) hSne
    obtain ⟨haS, hbS⟩ := Finset.mem_product.mp hab_mem
    have ha : triodSizeVertex T a = triodSize T := (Finset.mem_filter.mp haS).2
    have hb : triodSizeVertex T b = triodSize T := (Finset.mem_filter.mp hbS).2
    refine ⟨a, b, hT.uniquePath a b, hT.uniquePath_isPath a b, fun w hw ↦ ?_⟩
    by_contra hw_not
    let H := hT.pathSubgraph a b
    let hH := hT.isSubtree_pathSubgraph a b
    let x := (hT.nearestSubtreeVertex hH w).1
    have hx_supp : x ∈ (hT.uniquePath a b).support :=
      hT.mem_verts_pathSubgraph_iff.mp (hT.nearestSubtreeVertex hH w).2
    have hxw : x ≠ w := fun h ↦ hw_not (h ▸ hx_supp)
    have hwa : T.dist w a = T.dist w x + T.dist x a :=
      hT.nearestSubtreeVertex_spec hH w ⟨a, hT.left_mem_verts_pathSubgraph a b⟩
    have hwb : T.dist w b = T.dist w x + T.dist x b :=
      hT.nearestSubtreeVertex_spec hH w ⟨b, hT.right_mem_verts_pathSubgraph a b⟩
    have hx_wa : x ∈ (hT.uniquePath w a).support :=
      (hT.isAncestor_def w x a).mp (hT.isAncestor_iff_dist_add_dist_eq.mpr hwa.symm)
    have hx_wb : x ∈ (hT.uniquePath w b).support :=
      (hT.isAncestor_def w x b).mp (hT.isAncestor_iff_dist_add_dist_eq.mpr hwb.symm)
    have hw_pos : 0 < T.dist w x := hT.connected.pos_dist_of_ne hxw.symm
    have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
    have hxa : x ≠ a := by
      intro hxeq
      have hle := hab_max (w, b) (Finset.mem_product.mpr ⟨hwS, hbS⟩)
      dsimp only at hle
      rw [hxeq] at hw_pos hwb
      have hcomm : T.dist w b = T.dist b w := SimpleGraph.dist_comm
      omega
    have hxb : x ≠ b := by
      intro hxeq
      have hle := hab_max (a, w) (Finset.mem_product.mpr ⟨haS, hwS⟩)
      dsimp only at hle
      rw [hxeq] at hw_pos hwa
      have hcomm1 : T.dist a b = T.dist b a := SimpleGraph.dist_comm
      have hcomm2 : T.dist w a = T.dist a w := SimpleGraph.dist_comm
      omega
    let Ca : DeletedComponent T x := deletedCompOf hxa.symm
    let Cb : DeletedComponent T x := deletedCompOf hxb.symm
    let Cw : DeletedComponent T x := deletedCompOf hxw.symm
    have hab_ne : Ca ≠ Cb := (mem_uniquePath_support_iff_deletedCompOf_ne hT hxa.symm hxb.symm).mp
      hx_supp
    have haw_ne : Ca ≠ Cw := Ne.symm <|
      (mem_uniquePath_support_iff_deletedCompOf_ne hT hxw.symm hxa.symm).mp hx_wa
    have hbw_ne : Cb ≠ Cw := Ne.symm <|
      (mem_uniquePath_support_iff_deletedCompOf_ne hT hxw.symm hxb.symm).mp hx_wb
    have hboost : ∀ {u : V} (hu : u ≠ x), triodSizeVertex T u = triodSize T →
        triodSize T + 1 ≤ (deletedCompOf (G := T) hu).reach := by
      intro u hu hu_eq
      have hle : triodSize T ≤ triodSizeVertex T u := hu_eq.ge
      obtain hzero | ⟨C₁, C₂, C₃, h12, -, -, h1, h2, -⟩ :=
        (le_triodSizeVertex_iff_exists_three hT).mp hle
      · omega
      · let Cx : DeletedComponent T u := deletedCompOf hu.symm
        have hx_in : x ∈ Cx.verts := self_mem_verts_deletedCompOf hu.symm
        have hcomp_eq : deletedCompOf (G := T) (Cx.ne_of_mem_verts hx_in).symm =
            deletedCompOf (G := T) hu := rfl
        have hlt : ∃ C' : DeletedComponent T u, C' ≠ Cx ∧ triodSize T ≤ C'.reach := by
          by_cases h1x : C₁ = Cx
          · exact ⟨C₂, h1x ▸ h12.symm, h2⟩
          · exact ⟨C₁, h1x, h1⟩
        obtain ⟨C', hC'ne, hC'reach⟩ := hlt
        have hstrict := Cx.reach_lt_of_ne hT hC'ne hx_in
        rw [hcomp_eq] at hstrict
        omega
    have htri := le_triodSize_of_ne hT hab_ne haw_ne hbw_ne
      (hboost hxa.symm ha) (hboost hxb.symm hb) (hboost hxw.symm hw)
    omega

/-- In a finite tree, `nthCompReach T v 1` equals `(T.eccent v).toNat`. -/
theorem nthCompReach_one_eq_toNat_eccent [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) : nthCompReach T v 1 = (T.eccent v).toNat := by
  by_cases hnt : Nontrivial V
  · obtain ⟨u, hu⟩ := hT.connected.exists_dist_eq_toNat_eccent v
    have hne_zero : T.eccent v ≠ 0 := T.eccent_ne_zero v
    have hecc_pos : 1 ≤ (T.eccent v).toNat := by
      refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hne_zero ?_
      rw [← hT.connected.coe_toNat_eccent v, h0, Nat.cast_zero]
    have huv : u ≠ v := by
      rintro rfl
      simp only [SimpleGraph.dist_self] at hu
      omega
    let C : DeletedComponent T v := deletedCompOf huv
    have hle1 : (T.eccent v).toNat ≤ C.reach :=
      hu ▸ C.dist_le_reach_of_mem_verts hT.connected (self_mem_verts_deletedCompOf huv)
    have hle2 : C.reach ≤ nthCompReach T v 1 := C.reach_le_nthCompReach_one
    have hpos1 : 1 ≤ nthCompReach T v 1 := hecc_pos.trans (hle1.trans hle2)
    obtain ⟨S, hScard, hS⟩ := (le_nthCompReach_iff le_rfl hpos1).mp le_rfl
    obtain ⟨C', hC'S⟩ := Finset.card_pos.mp (hScard ▸ Nat.zero_lt_one)
    obtain ⟨w, -, hdw⟩ := C'.exists_mem_verts_dist_eq_reach hT.connected
    have hle3 : nthCompReach T v 1 ≤ (T.eccent v).toNat :=
      (hS C' hC'S).trans (hdw ▸ hT.connected.dist_le_toNat_eccent v w)
    exact le_antisymm hle3 (hle1.trans hle2)
  · have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    obtain ⟨u, hu⟩ := hT.connected.exists_dist_eq_toNat_eccent v
    rw [hsub.elim u v, SimpleGraph.dist_self] at hu
    have hempty : T.neighborSet v = ∅ := by
      ext x; simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj; exact hadj.ne (hsub.elim v x)
    have hlen : (sortedCompReaches T v).length = 0 := by
      rw [length_sortedCompReaches hT v, hempty, Set.ncard_empty]
    rw [hu.symm, nthCompReach_def, List.eq_nil_of_length_eq_zero hlen, List.getD_nil]

/-- For every vertex `v` of a nontrivial finite tree `T`, there exists a deleted component of
`T - {v}` realizing `nthCompReach T v 1` and containing a vertex at distance `(T.eccent v).toNat`
from `v`. -/
theorem exists_deletedComp_reach_eq_toNat_eccent [Finite V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) :
    ∃ C : DeletedComponent T v, C.reach = nthCompReach T v 1 ∧
      ∃ u ∈ C.verts, T.dist u v = (T.eccent v).toNat := by
  obtain ⟨u, hu⟩ := hT.connected.exists_dist_eq_toNat_eccent v
  have hne_zero : T.eccent v ≠ 0 := T.eccent_ne_zero v
  have hecc_pos : 1 ≤ (T.eccent v).toNat := by
    refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hne_zero ?_
    rw [← hT.connected.coe_toNat_eccent v, h0, Nat.cast_zero]
  have huv : u ≠ v := by
    rintro rfl
    simp only [SimpleGraph.dist_self] at hu
    omega
  let C : DeletedComponent T v := deletedCompOf huv
  have hle1 : (T.eccent v).toNat ≤ C.reach :=
    hu ▸ C.dist_le_reach_of_mem_verts hT.connected (self_mem_verts_deletedCompOf huv)
  have hle2 : C.reach ≤ nthCompReach T v 1 := C.reach_le_nthCompReach_one
  rw [nthCompReach_one_eq_toNat_eccent hT v] at hle2 ⊢
  refine ⟨C, le_antisymm hle2 hle1, u, self_mem_verts_deletedCompOf huv, ?_⟩
  rw [SimpleGraph.dist_comm, hu]

/-- Every deleted component of `T - {v}` distinct from `parentDeletedComp hT hv` has reach strictly
less than `T.radius.toNat`. -/
theorem reach_lt_toNat_radius_of_ne_parentDeletedComp [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {c v : V} (hc : c ∈ T.center) (hv : v ≠ c)
    {C : DeletedComponent T v} (hC : C ≠ parentDeletedComp hT hv) :
    C.reach < T.radius.toNat := by
  obtain ⟨u, huC, hdist⟩ := C.exists_mem_verts_dist_eq_reach hT.connected
  have hc_notC : c ∉ C.verts := fun hcC ↦
    hC (DeletedComponent.eq_of_mem_verts_of_mem_verts hcC (root_mem_verts_parentDeletedComp hT hv))
  have hadd := C.dist_eq_add_of_mem_verts_of_notMem hT huC hc_notC
  have hcu : T.dist u c ≤ T.radius.toNat := by
    rw [← (mem_center_iff_toNat_eccent_eq hT.connected).mp hc, SimpleGraph.dist_comm]
    exact hT.connected.dist_le_toNat_eccent c u
  have hpos : 1 ≤ T.dist v c := hT.connected.pos_dist_of_ne hv
  have hcomm : T.dist u v = T.dist v u := SimpleGraph.dist_comm
  omega

/-- The parent deleted component at any non-root vertex `v ≠ c` (with `c ∈ T.center`) has reach at
least `T.radius.toNat`. -/
theorem toNat_radius_le_reach_parentDeletedComp [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {c v : V} (hc : c ∈ T.center) (hv : v ≠ c) :
    T.radius.toNat ≤ (parentDeletedComp hT hv).reach := by
  have : Nontrivial V := ⟨v, c, hv⟩
  obtain ⟨C, hCreach, -⟩ := exists_deletedComp_reach_eq_toNat_eccent hT v
  rw [nthCompReach_one_eq_toNat_eccent hT v] at hCreach
  have hrad_le : T.radius.toNat ≤ C.reach :=
    hCreach.symm ▸ hT.connected.toNat_radius_le_toNat_eccent v
  by_cases hC : C = parentDeletedComp hT hv
  · exact hC ▸ hrad_le
  · have hlt := reach_lt_toNat_radius_of_ne_parentDeletedComp hT hc hv hC
    omega

/-- The parent deleted component at `v ≠ c` (`c ∈ T.center`) has reach equal to
`(T.eccent v).toNat`. -/
theorem reach_parentDeletedComp_eq_toNat_eccent [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {c v : V} (hc : c ∈ T.center) (hv : v ≠ c) :
    (parentDeletedComp hT hv).reach = (T.eccent v).toNat := by
  have : Nontrivial V := ⟨v, c, hv⟩
  obtain ⟨C, hCreach, -⟩ := exists_deletedComp_reach_eq_toNat_eccent hT v
  rw [nthCompReach_one_eq_toNat_eccent hT v] at hCreach
  have hC : C = parentDeletedComp hT hv := by
    by_contra hne
    have hlt := reach_lt_toNat_radius_of_ne_parentDeletedComp hT hc hv hne
    have hle := hT.connected.toNat_radius_le_toNat_eccent v
    omega
  exact hC ▸ hCreach

/-- The parent deleted component at `v ≠ c` (`c ∈ T.center`) realizes `nthCompReach T v 1`. -/
theorem reach_parentDeletedComp_eq_nthCompReach_one [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {c v : V} (hc : c ∈ T.center) (hv : v ≠ c) :
    (parentDeletedComp hT hv).reach = nthCompReach T v 1 := by
  rw [reach_parentDeletedComp_eq_toNat_eccent hT hc hv, nthCompReach_one_eq_toNat_eccent hT v]

/-- Uniqueness form of the parent-component lemma: for `c ∈ T.center` and `v ≠ c`, a component
`C : DeletedComponent T v` attains `nthCompReach T v 1` if and only if
`C = parentDeletedComp hT hv`. -/
theorem reach_eq_nthCompReach_one_iff_eq_parentDeletedComp [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {c v : V} (hc : c ∈ T.center) (hv : v ≠ c) (C : DeletedComponent T v) :
    C.reach = nthCompReach T v 1 ↔ C = parentDeletedComp hT hv := by
  constructor
  · intro hC
    by_contra hne
    have hlt := reach_lt_toNat_radius_of_ne_parentDeletedComp hT hc hv hne
    have hrad := toNat_radius_le_reach_parentDeletedComp hT hc hv
    rw [reach_parentDeletedComp_eq_nthCompReach_one hT hc hv] at hrad
    omega
  · rintro rfl
    exact reach_parentDeletedComp_eq_nthCompReach_one hT hc hv

/-- Non-increasing sorted list of `subtreeHeight hT r u + 1` over children `u` of `v` in
`(T, r)`. -/
noncomputable def sortedChildReaches [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (r v : V) : List ℕ :=
  (((Set.toFinite (hT.children r v)).toFinset.val.map
    (fun u ↦ subtreeHeight hT r u + 1)).sort).reverse

/-- Definitional characterization of `sortedChildReaches`. -/
theorem sortedChildReaches_def [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    sortedChildReaches hT r v =
      (((Set.toFinite (hT.children r v)).toFinset.val.map
        (fun u ↦ subtreeHeight hT r u + 1)).sort).reverse := rfl

/-- `sortedChildReaches hT r v` is sorted in non-increasing order. -/
theorem sortedChildReaches_pairwise_ge [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    (sortedChildReaches hT r v).Pairwise (· ≥ ·) := by
  rw [sortedChildReaches_def]
  exact List.pairwise_reverse.mpr (Multiset.pairwise_sort _ (· ≤ ·))

/-- Multiset characterization of `sortedChildReaches hT r v`. -/
theorem coe_sortedChildReaches [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    ((sortedChildReaches hT r v : List ℕ) : Multiset ℕ) =
      (Set.toFinite (hT.children r v)).toFinset.val.map (fun u ↦ subtreeHeight hT r u + 1) := by
  rw [sortedChildReaches_def, Multiset.coe_reverse, Multiset.sort_eq]

private theorem getD_zero_eq_sup_of_coe_eq {α : Type*} {L : List ℕ} (hL : L.Pairwise (· ≥ ·))
    {S : Finset α} {f : α → ℕ} (hcoe : (L : Multiset ℕ) = S.val.map f) :
    L.getD 0 0 = S.sup f := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.empty_val, Multiset.map_zero, Multiset.coe_eq_zero] at hcoe
    simp [hcoe]
  · cases L with
    | nil =>
      obtain ⟨a, ha⟩ := hne
      have hmem : f a ∈ (([] : List ℕ) : Multiset ℕ) :=
        hcoe ▸ Multiset.mem_map.mpr ⟨a, ha, rfl⟩
      simp at hmem
    | cons a L' =>
      obtain ⟨ha, -⟩ := List.pairwise_cons.mp hL
      have ha_mem : a ∈ (a :: L' : List ℕ) := List.mem_cons_self
      have ha_mset : a ∈ S.val.map f := hcoe ▸ Multiset.mem_coe.mpr ha_mem
      obtain ⟨u₀, hu₀, hu₀_eq⟩ := Multiset.mem_map.mp ha_mset
      have hle1 : a ≤ S.sup f := hu₀_eq ▸ Finset.le_sup (f := f) hu₀
      have hle2 : S.sup f ≤ a := Finset.sup_le fun u hu ↦ by
        have hmem : f u ∈ ((a :: L' : List ℕ) : Multiset ℕ) :=
          hcoe ▸ Multiset.mem_map.mpr ⟨u, hu, rfl⟩
        rcases List.mem_cons.mp (Multiset.mem_coe.mp hmem) with rfl | hmem'
        · exact le_rfl
        · exact ha _ hmem'
      simp only [List.getD_cons_zero]
      exact le_antisymm hle1 hle2

/-- `subtreeHeight hT r v` equals `(sortedChildReaches hT r v).getD 0 0`. -/
theorem subtreeHeight_eq_getD_zero_sortedChildReaches [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) :
    subtreeHeight hT r v = (sortedChildReaches hT r v).getD 0 0 := by
  rw [subtreeHeight_eq_finset_sup_children hT r v]
  exact (getD_zero_eq_sup_of_coe_eq (sortedChildReaches_pairwise_ge hT r v)
    (coe_sortedChildReaches hT r v)).symm

private theorem finset_attach_map_childDeletedComp_val [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) :
    let S := (Set.toFinite (hT.children r v)).toFinset
    let f : {u : V // u ∈ S} → DeletedComponent T v :=
      fun u ↦ childDeletedComp hT ((hT.mem_children_iff).mp ((Set.Finite.mem_toFinset _).mp u.2))
    have hf : Function.Injective f := fun _ _ heq ↦
      Subtype.ext (childDeletedComp_injective hT _ _ heq)
    ((S.attach.map ⟨f, hf⟩).val.map DeletedComponent.reach) =
      S.val.map (fun u ↦ subtreeHeight hT r u + 1) := by
  intro S f hf
  rw [Finset.map_val, Multiset.map_map]
  have hattach : (S.attach.map (Function.Embedding.subtype fun u ↦ u ∈ S)).val.map
      (fun u ↦ subtreeHeight hT r u + 1) = S.val.map (fun u ↦ subtreeHeight hT r u + 1) := by
    rw [Finset.attach_map_val]
  rw [← hattach, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun u _ ↦ ?_
  exact reach_childDeletedComp hT ((hT.mem_children_iff).mp ((Set.Finite.mem_toFinset _).mp u.2))

/-- At the root `r`, the multiset of deleted-component reaches equals that of
`sortedChildReaches hT r r`. -/
theorem coe_sortedCompReaches_root [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ((sortedCompReaches T r : List ℕ) : Multiset ℕ) =
      ((sortedChildReaches hT r r : List ℕ) : Multiset ℕ) := by
  classical
  let _ : Fintype ↥({r}ᶜ : Set V) := Fintype.ofFinite _
  let _ : Fintype (DeletedComponent T r) := Fintype.ofFinite _
  let S := (Set.toFinite (hT.children r r)).toFinset
  let f : {u : V // u ∈ S} → DeletedComponent T r :=
    fun u ↦ childDeletedComp hT ((hT.mem_children_iff).mp ((Set.Finite.mem_toFinset _).mp u.2))
  have hf : Function.Injective f := fun _ _ heq ↦
    Subtype.ext (childDeletedComp_injective hT _ _ heq)
  have huniv : S.attach.map ⟨f, hf⟩ = Finset.univ := by
    ext C
    simp only [Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_univ, iff_true]
    obtain ⟨u, ⟨hu, hC⟩, -⟩ := eq_childDeletedComp_of_root hT r C
    exact ⟨⟨u, (Set.Finite.mem_toFinset _).mpr ((hT.mem_children_iff).mpr hu)⟩, hC.symm⟩
  rw [coe_sortedCompReaches T r, ← huniv, coe_sortedChildReaches hT r r]
  exact finset_attach_map_childDeletedComp_val hT r r

/-- At the root `r`, `sortedCompReaches T r` equals `sortedChildReaches hT r r`. -/
theorem sortedCompReaches_root [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    sortedCompReaches T r = sortedChildReaches hT r r :=
  (Multiset.coe_eq_coe.mp (coe_sortedCompReaches_root hT r)).eq_of_pairwise'
    (sortedCompReaches_pairwise_ge T r) (sortedChildReaches_pairwise_ge hT r r)

/-- At any non-root vertex `v ≠ r`, the multiset of deleted-component reaches decomposes as
`(parentDeletedComp hT hv).reach` cons the child reaches `sortedChildReaches hT r v`. -/
theorem coe_sortedCompReaches_ne_root [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {r v : V}
    (hv : v ≠ r) :
    ((sortedCompReaches T v : List ℕ) : Multiset ℕ) =
      (parentDeletedComp hT hv).reach ::ₘ ((sortedChildReaches hT r v : List ℕ) : Multiset ℕ) := by
  classical
  let _ : Fintype ↥({v}ᶜ : Set V) := Fintype.ofFinite _
  let _ : Fintype (DeletedComponent T v) := Fintype.ofFinite _
  let S := (Set.toFinite (hT.children r v)).toFinset
  let f : {u : V // u ∈ S} → DeletedComponent T v :=
    fun u ↦ childDeletedComp hT ((hT.mem_children_iff).mp ((Set.Finite.mem_toFinset _).mp u.2))
  have hf : Function.Injective f := fun _ _ heq ↦
    Subtype.ext (childDeletedComp_injective hT _ _ heq)
  let Scomp : Finset (DeletedComponent T v) := S.attach.map ⟨f, hf⟩
  have hnot : parentDeletedComp hT hv ∉ Scomp := by
    simp only [Scomp, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and,
      not_exists]
    intro u heq
    exact childDeletedComp_ne_parentDeletedComp hT hv _ heq
  have huniv : insert (parentDeletedComp hT hv) Scomp = Finset.univ := by
    ext C
    simp only [Finset.mem_insert, Finset.mem_univ, iff_true, Scomp, Finset.mem_map,
      Finset.mem_attach, Function.Embedding.coeFn_mk, true_and]
    rcases eq_parentDeletedComp_or_exists_childDeletedComp hT hv C with rfl | ⟨u, hu, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨u, (Set.Finite.mem_toFinset _).mpr ((hT.mem_children_iff).mpr hu)⟩, rfl⟩
  rw [coe_sortedCompReaches T v, ← huniv, Finset.insert_val_of_notMem hnot, Multiset.map_cons,
    coe_sortedChildReaches hT r v]
  congr 1
  exact finset_attach_map_childDeletedComp_val hT r v

/-- When `T` is rooted at a center `c ∈ T.center` and `v ≠ c`, every child reach in
`sortedChildReaches hT c v` is strictly less than `T.radius.toNat`. -/
theorem mem_sortedChildReaches_lt_toNat_radius [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {c v : V} (hc : c ∈ T.center) (hv : v ≠ c) {x : ℕ}
    (hx : x ∈ sortedChildReaches hT c v) : x < T.radius.toNat := by
  have hx_mset : x ∈ ((sortedChildReaches hT c v : List ℕ) : Multiset ℕ) :=
    Multiset.mem_coe.mpr hx
  rw [coe_sortedChildReaches] at hx_mset
  obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hx_mset
  have hu' : hT.IsChild c v u := (hT.mem_children_iff).mp ((Set.Finite.mem_toFinset _).mp hu)
  rw [← reach_childDeletedComp hT hu']
  exact reach_lt_toNat_radius_of_ne_parentDeletedComp hT hc hv
    (childDeletedComp_ne_parentDeletedComp hT hv hu')

/-- When `T` is rooted at `c ∈ T.center` and `v ≠ c`, `sortedCompReaches T v` equals
`(parentDeletedComp hT hv).reach :: sortedChildReaches hT c v`. -/
theorem sortedCompReaches_of_mem_center_ne [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {c v : V} (hc : c ∈ T.center) (hv : v ≠ c) :
    sortedCompReaches T v = (parentDeletedComp hT hv).reach :: sortedChildReaches hT c v := by
  have hpair : ((parentDeletedComp hT hv).reach :: sortedChildReaches hT c v).Pairwise (· ≥ ·) := by
    refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, sortedChildReaches_pairwise_ge hT c v⟩
    have hlt := mem_sortedChildReaches_lt_toNat_radius hT hc hv hx
    have hle := toNat_radius_le_reach_parentDeletedComp hT hc hv
    omega
  have hperm : (sortedCompReaches T v).Perm
      ((parentDeletedComp hT hv).reach :: sortedChildReaches hT c v) :=
    Multiset.coe_eq_coe.mp (coe_sortedCompReaches_ne_root hT hv)
  exact hperm.eq_of_pairwise' (sortedCompReaches_pairwise_ge T v) hpair

/-- At any root `r`, `nthCompReach T r k` equals `(sortedChildReaches hT r r).getD (k - 1) 0`. -/
theorem nthCompReach_root_eq_getD [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (k : ℕ) : nthCompReach T r k = (sortedChildReaches hT r r).getD (k - 1) 0 := by
  rw [nthCompReach_def, sortedCompReaches_root hT r]

/-- At `v ≠ c` (`c ∈ T.center`), `nthCompReach T v (k + 2)` equals
`(sortedChildReaches hT c v).getD k 0`. -/
theorem nthCompReach_add_two_of_mem_center_ne [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {c v : V} (hc : c ∈ T.center) (hv : v ≠ c) (k : ℕ) :
    nthCompReach T v (k + 2) = (sortedChildReaches hT c v).getD k 0 := by
  rw [nthCompReach_def, sortedCompReaches_of_mem_center_ne hT hc hv]
  have hidx : k + 2 - 1 = k + 1 := by omega
  rw [hidx, List.getD_cons_succ]

/-- At any root `r`, `subtreeHeight hT r r = nthCompReach T r 1`. -/
theorem subtreeHeight_root_eq_nthCompReach_one [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) : subtreeHeight hT r r = nthCompReach T r 1 := by
  rw [subtreeHeight_eq_getD_zero_sortedChildReaches hT r r, nthCompReach_root_eq_getD hT r 1]

/-- For `v ≠ c` with `c ∈ T.center`, `subtreeHeight hT c v = nthCompReach T v 2`. -/
theorem subtreeHeight_eq_nthCompReach_two_of_ne [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {c v : V} (hc : c ∈ T.center) (hv : v ≠ c) :
    subtreeHeight hT c v = nthCompReach T v 2 := by
  rw [subtreeHeight_eq_getD_zero_sortedChildReaches hT c v,
    nthCompReach_add_two_of_mem_center_ne hT hc hv 0]

/-- In a finite tree rooted at a center `c`, the height of the subtree rooted at `v` equals
`nthCompReach T v 2` if `v ≠ c` and `nthCompReach T v 1` if `v = c`. -/
theorem subtreeHeight_eq_nthCompReach [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {c : V} (hc : c ∈ T.center) (v : V) :
    subtreeHeight hT c v =
      @ite ℕ (v ≠ c) (Classical.dec _) (nthCompReach T v 2) (nthCompReach T v 1) := by
  classical
  split_ifs with hv
  · exact subtreeHeight_eq_nthCompReach_two_of_ne hT hc hv
  · have hvc : v = c := not_not.mp hv
    rw [hvc]
    exact subtreeHeight_root_eq_nthCompReach_one hT c

/-- At the central root `c ∈ T.center`, `subtreeHeight hT c c = nthCompReach T c 1`. -/
theorem subtreeHeight_center_eq_nthCompReach_one [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {c : V} (hc : c ∈ T.center) :
    subtreeHeight hT c c = nthCompReach T c 1 := by
  rw [subtreeHeight_eq_nthCompReach hT hc c]
  classical
  split_ifs with h
  · exact (h rfl).elim
  · rfl

/-- At the central root `c ∈ T.center`, `subtreeHeight hT c c = T.radius.toNat`. -/
theorem subtreeHeight_center_eq_toNat_radius [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {c : V} (hc : c ∈ T.center) :
    subtreeHeight hT c c = T.radius.toNat := by
  rw [subtreeHeight_center_eq_nthCompReach_one hT hc, nthCompReach_one_eq_toNat_eccent hT c,
    (mem_center_iff_toNat_eccent_eq hT.connected).mp hc]

/-- At any root `r`, `triodSizeVertex T r = (sortedChildReaches hT r r).getD 2 0`. -/
theorem triodSizeVertex_root_eq_getD [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    triodSizeVertex T r = (sortedChildReaches hT r r).getD 2 0 := by
  rw [triodSizeVertex_eq_nthCompReach_three hT r, nthCompReach_root_eq_getD hT r 3]

/-- At `v ≠ c` (`c ∈ T.center`), `triodSizeVertex T v = (sortedChildReaches hT c v).getD 1 0`. -/
theorem triodSizeVertex_ne_center_eq_getD [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {c v : V} (hc : c ∈ T.center) (hv : v ≠ c) :
    triodSizeVertex T v = (sortedChildReaches hT c v).getD 1 0 := by
  rw [triodSizeVertex_eq_nthCompReach_three hT v, nthCompReach_add_two_of_mem_center_ne hT hc hv 1]

end SectionThreeLemmas

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete witness on the 4-vertex star `SimpleGraph.starGraph (0 : Fin 4)`: center `0`,
radius `1`, diameter `2`, rooted subtree heights `1` at `0` and `0` at `1`, and
`nthCompReach (SimpleGraph.starGraph 0) 1 1 = 2`. -/
theorem starGraph_four_center_and_height_witness :
    let T := SimpleGraph.starGraph (0 : Fin 4)
    let hT : T.IsTree := SimpleGraph.isTree_starGraph (0 : Fin 4)
    (0 : Fin 4) ∈ T.center ∧ T.radius.toNat = 1 ∧ T.center.ncard = 1 ∧
      subtreeHeight hT 0 0 = 1 ∧ subtreeHeight hT 0 1 = 0 ∧ nthCompReach T 1 1 = 2 := by
  intro T hT
  have hrad_e : T.radius = 1 := SimpleGraph.isUniversal_starGraph_self.radius_eq_one
  have hecc0 : T.eccent 0 = 1 := SimpleGraph.isUniversal_starGraph_self.eccent_eq_one
  have hc0 : (0 : Fin 4) ∈ T.center :=
    (SimpleGraph.mem_center_iff 0).mpr (hecc0.trans hrad_e.symm)
  have hrad : T.radius.toNat = 1 := by rw [hrad_e, ENat.toNat_one]
  have h12 : T.dist 1 2 = 2 := by
    have h10 : T.Adj 1 0 := SimpleGraph.starGraph_adj.mpr ⟨by decide, Or.inr rfl⟩
    have h02 : T.Adj 0 2 := SimpleGraph.starGraph_adj.mpr ⟨by decide, Or.inl rfl⟩
    have hne12 : (1 : Fin 4) ≠ 2 := by decide
    have hnadj12 : ¬ T.Adj 1 2 := by simp [T, SimpleGraph.starGraph_adj]
    have hle2 : T.dist 1 2 ≤ 2 :=
      (hT.connected.dist_triangle (v := 0)).trans (by
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr h10, SimpleGraph.dist_eq_one_iff_adj.mpr h02])
    have hd0 : T.dist 1 2 ≠ 0 := mt hT.connected.dist_eq_zero_iff.mp hne12
    have hd1 : T.dist 1 2 ≠ 1 := mt SimpleGraph.dist_eq_one_iff_adj.mp hnadj12
    omega
  have hdiam_le : T.diam ≤ 2 := by
    refine (Nat.cast_le (α := ℕ∞)).mp ?_
    rw [SimpleGraph.natCast_diam_eq_ediam_iff.mpr hT.connected.ediam_ne_top]
    have hed : T.ediam ≤ 2 * T.eccent 0 := SimpleGraph.ediam_le_two_mul_eccent 0
    rw [hecc0, mul_one] at hed
    exact hed
  have hdiam : T.diam = 2 := le_antisymm hdiam_le (h12 ▸ SimpleGraph.dist_le_diam
    hT.connected.ediam_ne_top)
  have hncard : T.center.ncard = 1 := by
    rw [center_eq_singleton_of_diam_even hT (h12.trans hdiam.symm) (by rw [hdiam]),
      Set.ncard_singleton]
  have hh0 : subtreeHeight hT 0 0 = 1 :=
    (subtreeHeight_center_eq_toNat_radius hT hc0).trans hrad
  have hch1 : hT.children 0 1 = ∅ := by
    ext u
    simp only [SimpleGraph.IsTree.mem_children_iff, Set.mem_empty_iff_false, iff_false]
    intro hu
    have hd : T.dist 0 u = T.dist 0 1 + 1 := (hT.isChild_iff_adj_and_dist_eq.mp hu).2
    have hd01 : T.dist 0 1 = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.starGraph_adj.mpr ⟨by decide, Or.inl rfl⟩)
    have hle : T.dist 0 u ≤ 1 := by
      have hed := SimpleGraph.edist_le_eccent (G := T) (u := 0) (v := u)
      rw [hecc0, ← (hT.connected 0 u).coe_dist_eq_edist] at hed
      exact Nat.cast_le.mp hed
    omega
  have hh1 : subtreeHeight hT 0 1 = 0 := subtreeHeight_eq_zero_of_children_empty hT hch1
  have h1c : nthCompReach T 1 1 = 2 := by
    rw [nthCompReach_one_eq_toNat_eccent hT 1,
      toNat_eccent_eq_max_dist_of_dist_eq_diam hT (h12.trans hdiam.symm) 1,
      SimpleGraph.dist_self, h12]
    rfl
  exact ⟨hc0, hrad, hncard, hh0, hh1, h1c⟩

/-- Concrete bi-central witness on `SimpleGraph.pathGraph 4`: diameter `3`, radius `2`,
`center.ncard = 2`, and `triodSize = 0`. -/
theorem pathGraph_four_bicentral_witness :
    let T := SimpleGraph.pathGraph 4
    T.diam = 3 ∧ T.radius.toNat = 2 ∧ T.center.ncard = 2 ∧ triodSize T = 0 := by
  intro T
  have hT : T.IsTree := SimpleGraph.isTree_pathGraph_add_one 3
  have hdiam : T.diam = 3 := SimpleGraph.diam_pathGraph_four
  have hrad : T.radius.toNat = 2 := by
    rw [toNat_radius_eq_diam_add_one_div_two hT, hdiam]
  have hd03 : T.dist 0 3 = 3 := by
    rw [SimpleGraph.dist_pathGraph_eq_natDist]; decide
  have hncard : T.center.ncard = 2 := by
    obtain ⟨hadj, hpair⟩ := center_eq_pair_of_diam_odd hT (hd03.trans hdiam.symm) (by rw [hdiam])
    rw [hpair, Set.ncard_pair hadj.ne]
  have htri : triodSize T = 0 :=
    (triodSize_eq_zero_iff_isPathGraph hT).mpr (isPathGraph_pathGraph (by decide))
  exact ⟨hdiam, hrad, hncard, htri⟩

end Witnesses

end Papers.arxiv_2412_03266
