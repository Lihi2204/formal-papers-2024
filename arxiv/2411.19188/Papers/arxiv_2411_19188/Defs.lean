module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex S. A. Alochukwu, Audace A. V.
   Dossou-Olory, Fadekemi J. Osaye, Valisoa R. M. Rakotonarivo, Shashank Ravichandran, Sarah J.
   Selkirk, Hua Wang, Hays Whitlatch, "Characterization of Trees with Maximum Security",
   arXiv:2411.19188, https://arxiv.org/abs/2411.19188, DOI:
   https://doi.org/10.46298/dmtcs.14872. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.KaryTree

/-!
# Rooted Leaves, Protection Number (Rank), Security, and Proper Binary Trees

Core definitions and structural API for Alochukwu et al.,
*Characterization of Trees with Maximum Security* (`arXiv:2411.19188`, DMTCS vol. 28:2, 2026),
formalized under standard Lean axioms:

1. Rooted leaves and leaf descendants (`IsRootedLeaf`, `rootedLeaves`, `numRootedLeaves`,
   `leafDescendants`).
2. Protection number (rank), security, and `l`-protected vertices (`protectionNumber`,
   `security`, `IsProtected`, `numProtected`), rank-transfer principles, and level counting.
3. Proper binary trees (`IsProperBinaryTree`), sector induction, and `|V| = 2 L - 1`.

## Main declarations

- `Papers.arxiv_2411_19188.IsRootedLeaf`, `Papers.arxiv_2411_19188.rootedLeaves`,
  `Papers.arxiv_2411_19188.numRootedLeaves`, `Papers.arxiv_2411_19188.leafDescendants`
- `Papers.arxiv_2411_19188.protectionNumber`, `Papers.arxiv_2411_19188.security`,
  `Papers.arxiv_2411_19188.IsProtected`, `Papers.arxiv_2411_19188.numProtected`
- `Papers.arxiv_2411_19188.le_protectionNumber_of_step_le`,
  `Papers.arxiv_2411_19188.protectionNumber_le_of_step_ge`,
  `Papers.arxiv_2411_19188.protectionNumber_eq_of_step_eq`
- `Papers.arxiv_2411_19188.IsProperBinaryTree`,
  `Papers.arxiv_2411_19188.card_eq_two_mul_numRootedLeaves_sub_one`

## Source correspondence

- Section 1 (`sec:intro`, Definition of Protection number, Definition of Security):
  `IsRootedLeaf`, `leafDescendants`, `protectionNumber`, `security`, `IsProtected`,
  `numProtected`, `security_eq_sum_numProtected`.
- Section 2 (`sec:binary-power`, proper binary trees): `IsProperBinaryTree`,
  `card_eq_two_mul_numRootedLeaves_sub_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_19188

open SimpleGraph

/-! ### 1. Rooted Leaves and Leaf Descendants -/

section RootedLeaves

variable {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}

/-- A vertex `v` is a *rooted leaf* of `(T, r)` if it has no children relative to `r`. -/
def IsRootedLeaf (hT : T.IsTree) (r v : V) : Prop := hT.children r v = ∅

theorem isRootedLeaf_def (hT : T.IsTree) (r v : V) :
    IsRootedLeaf hT r v ↔ hT.children r v = ∅ := Iff.rfl

@[simp, grind =] theorem isRootedLeaf_iff (hT : T.IsTree) {r v : V} :
    IsRootedLeaf hT r v ↔ ∀ w : V, ¬hT.IsChild r v w := by
  rw [isRootedLeaf_def, Set.eq_empty_iff_forall_notMem]; rfl

/-- Graph isomorphisms preserve and reflect rooted leaves. -/
theorem iso_isRootedLeaf_iff (e : T ≃g T') (hT : T.IsTree) {r v : V} :
    IsRootedLeaf (e.isTree_iff.mp hT) (e r) (e v) ↔ IsRootedLeaf hT r v := by
  rw [isRootedLeaf_def, isRootedLeaf_def, e.children_image hT r v, Set.image_eq_empty]

/-- Every vertex in a finite rooted tree has at least one rooted leaf descendant. -/
theorem exists_isRootedLeaf_descendant [Finite V] (hT : T.IsTree) (r v : V) :
    ∃ u ∈ hT.sector r v, IsRootedLeaf hT r u := by
  classical
  have := Fintype.ofFinite V
  let s : Finset V := Finset.univ.filter fun u ↦ u ∈ hT.sector r v
  have hs : s.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hT.self_mem_sector r v⟩⟩
  obtain ⟨u, hu_mem, hu_max⟩ := s.exists_max_image (T.vertexLength r) hs
  refine ⟨u, (Finset.mem_filter.mp hu_mem).2, (isRootedLeaf_iff hT).mpr fun w hw ↦ ?_⟩
  have := hu_max w (Finset.mem_filter.mpr
    ⟨Finset.mem_univ w, hT.isAncestor_trans (Finset.mem_filter.mp hu_mem).2 hw.isAncestor⟩)
  have := hw.vertexLength_eq; omega

/-- Degree of a non-root vertex equals `1` plus the number of its children. -/
theorem degree_eq_one_add_card_childrenFinset [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {r v : V} (hv : v ≠ r) : T.degree v = 1 + (hT.childrenFinset r v).card := by
  classical
  have hnot : hT.treeParent r v ∉ hT.childrenFinset r v := fun hc ↦ by
    rw [IsTree.mem_childrenFinset_iff] at hc
    have := hc.vertexLength_eq; have := hT.vertexLength_treeParent_add_one hv; omega
  have hnf : T.neighborFinset v = insert (hT.treeParent r v) (hT.childrenFinset r v) := by
    ext w; rw [Finset.mem_insert, mem_neighborFinset, IsTree.mem_childrenFinset_iff]
    refine ⟨fun hadj ↦ ((hT.adj_iff_isChild_or_isChild (o := r)).mp hadj).elim Or.inr
      fun hup ↦ Or.inl (hT.isAncestor_treeParent_of_isChild hup).symm, ?_⟩
    rintro (rfl | hc); exacts [(hT.adj_treeParent hv).symm, hc.adj]
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem hnot, add_comm]

/-- Degree of the root equals the number of its children. -/
theorem degree_root_eq_card_childrenFinset [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) : T.degree r = (hT.childrenFinset r r).card := by
  rw [← card_neighborFinset_eq_degree]; congr 1; ext w
  rw [mem_neighborFinset, IsTree.mem_childrenFinset_iff, hT.isChild_def]
  exact ⟨fun hadj ↦ ⟨hadj, hT.isAncestor_root r w⟩, fun h ↦ h.1⟩

/-- For any non-root vertex of a finite rooted tree, being a rooted leaf equals degree `1`. -/
theorem isRootedLeaf_iff_degree_eq_one_of_ne_root [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {r v : V} (hv : v ≠ r) : IsRootedLeaf hT r v ↔ T.degree v = 1 := by
  rw [degree_eq_one_add_card_childrenFinset hT hv, isRootedLeaf_def,
    ← hT.coe_childrenFinset r v, Finset.coe_eq_empty, ← Finset.card_eq_zero]; omega

/-- In a finite rooted full `k`-ary tree (`2 ≤ k`, `2 ≤ |V|`), rooted leaves equal degree `1`. -/
theorem isRootedLeaf_iff_degree_eq_one_of_fullKary [Fintype V] [DecidableRel T.Adj]
    {r : V} {k : ℕ} (hT : T.IsRootedFullKaryTree r k) (hk : 2 ≤ k) (hcard : 2 ≤ Fintype.card V)
    {v : V} : IsRootedLeaf hT.isTree r v ↔ T.degree v = 1 := by
  by_cases hv : v = r
  · subst v; obtain ⟨hTree, hfull⟩ := hT
    have hr_ne : (hTree.children r r).Nonempty := by
      have hlt : 1 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
      obtain ⟨w, -, hw⟩ := Finset.exists_mem_ne hlt r
      obtain ⟨c, ⟨hrc, _⟩, -⟩ := (hTree.mem_sector_ne_iff_existsUnique_child (o := r) (u := r)
        (v := w)).mp ⟨hTree.isAncestor_root r w, hw⟩
      exact ⟨c, hrc⟩
    have hnot : ¬IsRootedLeaf hTree r r :=
      fun h ↦ hr_ne.ne_empty ((isRootedLeaf_def hTree r r).mp h)
    have hnc : (hTree.children r r).ncard = k := ((hfull r).resolve_left hr_ne.ne_empty).2
    have hdeg : T.degree r = k := by
      rw [degree_root_eq_card_childrenFinset hTree r, ← hnc,
        Set.ncard_eq_toFinset_card _ (hTree.finite_children r r)]; congr 1
    exact ⟨fun h ↦ (hnot h).elim, fun h ↦ by omega⟩
  · exact isRootedLeaf_iff_degree_eq_one_of_ne_root hT.isTree hv

/-- The finset of rooted leaves of a finite rooted tree `(T, r)`. -/
noncomputable def rootedLeaves (hT : T.IsTree) [Fintype V] (r : V) : Finset V :=
  (Set.toFinite {v : V | IsRootedLeaf hT r v}).toFinset

theorem rootedLeaves_def (hT : T.IsTree) [Fintype V] (r : V) :
    rootedLeaves hT r = (Set.toFinite {v : V | IsRootedLeaf hT r v}).toFinset := by rfl

@[simp, grind =] theorem mem_rootedLeaves_iff (hT : T.IsTree) [Fintype V] {r v : V} :
    v ∈ rootedLeaves hT r ↔ IsRootedLeaf hT r v := Set.Finite.mem_toFinset _

/-- Every finite rooted tree has at least one rooted leaf. -/
theorem rootedLeaves_nonempty (hT : T.IsTree) [Fintype V] (r : V) :
    (rootedLeaves hT r).Nonempty := by
  obtain ⟨u, -, hu⟩ := exists_isRootedLeaf_descendant hT r r
  exact ⟨u, (mem_rootedLeaves_iff hT).mpr hu⟩

/-- Graph isomorphisms preserve the number of rooted leaves. -/
theorem iso_card_rootedLeaves_eq [Fintype V] [Fintype W] (e : T ≃g T') (hT : T.IsTree) (r : V) :
    (rootedLeaves hT r).card = (rootedLeaves (e.isTree_iff.mp hT) (e r)).card := by
  refine Finset.card_bij (fun v _ ↦ e v) (fun _ hv ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩)
  · rw [mem_rootedLeaves_iff] at hv ⊢; exact (iso_isRootedLeaf_iff e hT).mpr hv
  · rw [mem_rootedLeaves_iff] at hw ⊢; exact (iso_isRootedLeaf_iff e hT).mp (by simpa using hw)

/-- The number of rooted leaves of a finite rooted tree `(T, r)`. -/
noncomputable def numRootedLeaves (hT : T.IsTree) [Fintype V] (r : V) : ℕ :=
  (rootedLeaves hT r).card

theorem numRootedLeaves_def (hT : T.IsTree) [Fintype V] (r : V) :
    numRootedLeaves hT r = (rootedLeaves hT r).card := by rfl

/-- Every finite rooted tree has at least `1` rooted leaf. -/
theorem one_le_numRootedLeaves (hT : T.IsTree) [Fintype V] (r : V) : 1 ≤ numRootedLeaves hT r :=
  Finset.card_pos.mpr (rootedLeaves_nonempty hT r)

/-- Graph isomorphisms preserve `numRootedLeaves`. -/
theorem iso_numRootedLeaves_eq [Fintype V] [Fintype W] (e : T ≃g T') (hT : T.IsTree) (r : V) :
    numRootedLeaves hT r = numRootedLeaves (e.isTree_iff.mp hT) (e r) :=
  iso_card_rootedLeaves_eq e hT r

/-- The finset of rooted-leaf descendants of `v` in `(T, r)`. -/
noncomputable def leafDescendants (hT : T.IsTree) [Fintype V] (r v : V) : Finset V :=
  (Set.toFinite {u : V | u ∈ hT.sector r v ∧ IsRootedLeaf hT r u}).toFinset

theorem leafDescendants_def (hT : T.IsTree) [Fintype V] (r v : V) :
    leafDescendants hT r v =
      (Set.toFinite {u : V | u ∈ hT.sector r v ∧ IsRootedLeaf hT r u}).toFinset := by rfl

@[simp, grind =] theorem mem_leafDescendants_iff (hT : T.IsTree) [Fintype V] {r v u : V} :
    u ∈ leafDescendants hT r v ↔ u ∈ hT.sector r v ∧ IsRootedLeaf hT r u :=
  Set.Finite.mem_toFinset _

/-- Every vertex in a finite rooted tree has a nonempty finset of leaf descendants. -/
theorem leafDescendants_nonempty (hT : T.IsTree) [Fintype V] (r v : V) :
    (leafDescendants hT r v).Nonempty :=
  let ⟨u, h1, h2⟩ := exists_isRootedLeaf_descendant hT r v
  ⟨u, (mem_leafDescendants_iff hT).mpr ⟨h1, h2⟩⟩

/-- For a rooted leaf `v`, its only leaf descendant is `{v}`. -/
theorem leafDescendants_eq_singleton_of_isRootedLeaf (hT : T.IsTree) [Fintype V] {r v : V}
    (hv : IsRootedLeaf hT r v) : leafDescendants hT r v = {v} := by
  ext u; rw [mem_leafDescendants_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hu_sec, _⟩ ↦ by_contra fun huv ↦ ?_,
    fun huv ↦ by subst huv; exact ⟨hT.self_mem_sector r u, hv⟩⟩
  obtain ⟨c, ⟨hvc, -⟩, -⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := v) (v := u)).mp ⟨hu_sec, huv⟩
  exact ((isRootedLeaf_iff hT).mp hv c) hvc

/-- For a non-leaf vertex `v`, leaf descendants are precisely leaf descendants of its children. -/
theorem mem_leafDescendants_of_not_isRootedLeaf (hT : T.IsTree) [Fintype V] {r v u : V}
    (hv : ¬IsRootedLeaf hT r v) :
    u ∈ leafDescendants hT r v ↔ ∃ c ∈ hT.children r v, u ∈ leafDescendants hT r c := by
  simp only [mem_leafDescendants_iff, IsTree.mem_children_iff]
  refine ⟨fun ⟨hu_sec, hu_leaf⟩ ↦ ?_, fun ⟨c, hvc, huc, hu⟩ ↦
    ⟨hT.isAncestor_trans hvc.isAncestor huc, hu⟩⟩
  have huv : u ≠ v := fun h ↦ hv (h ▸ hu_leaf)
  obtain ⟨c, ⟨hvc, huc⟩, -⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := v) (v := u)).mp ⟨hu_sec, huv⟩
  exact ⟨c, hvc, huc, hu_leaf⟩

/-- Leaf-descendant count of a non-leaf vertex equals the sum over its children. -/
theorem card_leafDescendants_eq_sum_children (hT : T.IsTree) [Fintype V] [T.LocallyFinite]
    {r v : V} (hv : ¬IsRootedLeaf hT r v) :
    (leafDescendants hT r v).card =
      ∑ c ∈ hT.childrenFinset r v, (leafDescendants hT r c).card := by
  classical
  have hunion :
      leafDescendants hT r v = (hT.childrenFinset r v).biUnion (leafDescendants hT r) := by
    ext u; rw [mem_leafDescendants_of_not_isRootedLeaf hT hv, Finset.mem_biUnion]
    simp only [IsTree.mem_childrenFinset_iff, IsTree.mem_children_iff]
  have hdisj : (hT.childrenFinset r v : Set V).PairwiseDisjoint (leafDescendants hT r) := by
    intro c₁ hc₁ c₂ hc₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro u hu₁ hu₂; rw [Finset.mem_coe, IsTree.mem_childrenFinset_iff] at hc₁ hc₂
    rw [mem_leafDescendants_iff] at hu₁ hu₂
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) hu₁.1 hu₂.1
  rw [hunion, Finset.card_biUnion hdisj]

/-- Leaf descendants of the root `r` are precisely all rooted leaves of `(T, r)`. -/
theorem leafDescendants_root_eq_rootedLeaves (hT : T.IsTree) [Fintype V] (r : V) :
    leafDescendants hT r r = rootedLeaves hT r := by
  ext u; simp [mem_leafDescendants_iff, mem_rootedLeaves_iff]

end RootedLeaves

/-! ### 2. Protection Number (Rank), Security, and `l`-Protected Vertices -/

section ProtectionAndSecurity

variable {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}

/-- The *protection number* (or *rank*) of vertex `v` in `(T, r)`: the minimum distance from `v`
to any rooted-leaf descendant of `v`. -/
noncomputable def protectionNumber (hT : T.IsTree) [Fintype V] (r v : V) : ℕ :=
  (leafDescendants hT r v).inf' (leafDescendants_nonempty hT r v) (fun u ↦ T.dist u v)

theorem protectionNumber_def (hT : T.IsTree) [Fintype V] (r v : V) :
    protectionNumber hT r v =
      (leafDescendants hT r v).inf' (leafDescendants_nonempty hT r v) (fun u ↦ T.dist u v) := by
  rfl

/-- The protection number of `v` is at most the distance to any leaf descendant of `v`. -/
theorem protectionNumber_le_dist (hT : T.IsTree) [Fintype V] {r v u : V}
    (hu : u ∈ leafDescendants hT r v) : protectionNumber hT r v ≤ T.dist u v :=
  Finset.inf'_le (fun w ↦ T.dist w v) hu

theorem le_protectionNumber_iff (hT : T.IsTree) [Fintype V] {r v : V} {n : ℕ} :
    n ≤ protectionNumber hT r v ↔ ∀ u ∈ leafDescendants hT r v, n ≤ T.dist u v :=
  Finset.le_inf'_iff (leafDescendants_nonempty hT r v) (fun w ↦ T.dist w v)

/-- Some leaf descendant of `v` realizes `protectionNumber hT r v`. -/
theorem exists_leaf_dist_eq_protectionNumber (hT : T.IsTree) [Fintype V] (r v : V) :
    ∃ u ∈ leafDescendants hT r v, T.dist u v = protectionNumber hT r v := by
  obtain ⟨u, hu, hd⟩ :=
    Finset.exists_mem_eq_inf' (leafDescendants_nonempty hT r v) (fun w ↦ T.dist w v)
  exact ⟨u, hu, hd.symm⟩

@[simp, grind =] theorem protectionNumber_eq_zero_iff (hT : T.IsTree) [Fintype V] {r v : V} :
    protectionNumber hT r v = 0 ↔ IsRootedLeaf hT r v := by
  refine ⟨fun hzero ↦ ?_, fun hleaf ↦ ?_⟩
  · obtain ⟨u, hu, hdist⟩ := exists_leaf_dist_eq_protectionNumber hT r v
    rw [hzero, hT.connected.dist_eq_zero_iff] at hdist
    exact hdist ▸ ((mem_leafDescendants_iff hT).mp hu).2
  · have hle := protectionNumber_le_dist hT ((mem_leafDescendants_iff hT).mpr
      ⟨hT.self_mem_sector r v, hleaf⟩)
    rw [dist_self] at hle; omega

/-- Non-leaf vertices have strictly positive protection number. -/
theorem protectionNumber_pos_of_not_isRootedLeaf (hT : T.IsTree) [Fintype V] {r v : V}
    (hv : ¬IsRootedLeaf hT r v) : 0 < protectionNumber hT r v :=
  Nat.pos_of_ne_zero (mt (protectionNumber_eq_zero_iff hT).mp hv)

/-- If `c` is a child of `v` and `u` is in `c`'s sector, `T.dist u v = 1 + T.dist u c`. -/
theorem dist_eq_one_add_dist_of_isChild_of_mem_sector (hT : T.IsTree) {r v c u : V}
    (hc : hT.IsChild r v c) (hu : u ∈ hT.sector r c) : T.dist u v = 1 + T.dist u c := by
  have := hT.isAncestor_iff_dist_add_dist_eq.mp hc.isAncestor
  have : T.dist v c = 1 := dist_eq_one_iff_adj.mpr hc.adj
  have := hT.isAncestor_iff_dist_add_dist_eq.mp hu
  have := hT.isAncestor_iff_dist_add_dist_eq.mp (hT.isAncestor_trans hc.isAncestor hu)
  rw [T.dist_comm (u := u) (v := v), T.dist_comm (u := u) (v := c)]; omega

/-- Protection number of a non-leaf vertex equals `1` plus the minimum over its children. -/
theorem protectionNumber_eq_one_add_inf'_children (hT : T.IsTree) [Fintype V] [T.LocallyFinite]
    {r v : V} (hc : (hT.childrenFinset r v).Nonempty) :
    protectionNumber hT r v =
      1 + (hT.childrenFinset r v).inf' hc (fun c ↦ protectionNumber hT r c) := by
  have hnotleaf : ¬IsRootedLeaf hT r v := fun hl ↦ by
    obtain ⟨c, hcm⟩ := hc; rw [IsTree.mem_childrenFinset_iff] at hcm
    exact ((isRootedLeaf_iff hT).mp hl c) hcm
  refine le_antisymm ?_ ?_
  · obtain ⟨c, hcm, hceq⟩ := Finset.exists_mem_eq_inf' hc (fun c ↦ protectionNumber hT r c)
    obtain ⟨u, hu_mem, _⟩ := exists_leaf_dist_eq_protectionNumber hT r c
    rw [IsTree.mem_childrenFinset_iff] at hcm
    have := protectionNumber_le_dist hT
      ((mem_leafDescendants_of_not_isRootedLeaf hT hnotleaf).mpr ⟨c, hcm, hu_mem⟩)
    have := dist_eq_one_add_dist_of_isChild_of_mem_sector hT hcm
      ((mem_leafDescendants_iff hT).mp hu_mem).1
    rw [hceq]; omega
  · obtain ⟨u, hu_mem, _⟩ := exists_leaf_dist_eq_protectionNumber hT r v
    obtain ⟨c, hc_mem, hu_c⟩ := (mem_leafDescendants_of_not_isRootedLeaf hT hnotleaf).mp hu_mem
    have := Finset.inf'_le (fun x ↦ protectionNumber hT r x)
      ((hT.mem_childrenFinset_iff).mpr hc_mem)
    have := protectionNumber_le_dist hT hu_c
    have := dist_eq_one_add_dist_of_isChild_of_mem_sector hT hc_mem
      ((mem_leafDescendants_iff hT).mp hu_c).1
    omega

/-- Binary-child formula for `protectionNumber` when `v` has child set `{c₁, c₂}`. -/
theorem protectionNumber_eq_one_add_min (hT : T.IsTree) [Fintype V] {r v c₁ c₂ : V}
    (hch : hT.children r v = {c₁, c₂}) :
    protectionNumber hT r v = 1 + min (protectionNumber hT r c₁) (protectionNumber hT r c₂) := by
  classical
  have hfin : hT.childrenFinset r v = {c₁, c₂} := by
    ext x; rw [IsTree.mem_childrenFinset_iff, ← IsTree.mem_children_iff, hch]; simp
  rw [protectionNumber_eq_one_add_inf'_children hT ⟨c₁, by rw [hfin]; simp⟩]
  simp only [hfin, Finset.inf'_insert (H := Finset.singleton_nonempty c₂), Finset.inf'_singleton]

/-- Graph isomorphisms preserve `protectionNumber`. -/
theorem iso_protectionNumber_eq [Fintype V] [Fintype W] (e : T ≃g T') (hT : T.IsTree)
    (r v : V) : protectionNumber (e.isTree_iff.mp hT) (e r) (e v) = protectionNumber hT r v := by
  let hT' := e.isTree_iff.mp hT
  have himg : ∀ u : V, u ∈ leafDescendants hT r v ↔ e u ∈ leafDescendants hT' (e r) (e v) :=
    fun u ↦ by
      rw [mem_leafDescendants_iff, mem_leafDescendants_iff, IsTree.mem_sector_iff,
        IsTree.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq,
        hT'.isAncestor_iff_dist_add_dist_eq, e.dist_eq, e.dist_eq, e.dist_eq,
        iso_isRootedLeaf_iff e hT]
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu, hdist⟩ := exists_leaf_dist_eq_protectionNumber hT r v
    have hle := protectionNumber_le_dist hT' ((himg u).mp hu); rwa [e.dist_eq, hdist] at hle
  · obtain ⟨w, hw, hdist⟩ := exists_leaf_dist_eq_protectionNumber hT' (e r) (e v)
    obtain ⟨u, rfl⟩ := e.surjective w
    have hle := protectionNumber_le_dist hT ((himg u).mpr hw); rwa [← e.dist_eq u v, hdist] at hle

private theorem mem_sector_of_mem_uniquePath (hT : T.IsTree) {r v x y w : V}
    (hx : x ∈ hT.sector r v) (hy : y ∈ hT.sector r v)
    (hw : w ∈ (hT.uniquePath x y).support) : w ∈ hT.sector r v := by
  classical
  have hroot : ∀ {z : V}, z ∈ hT.sector r v → w ∈ (hT.uniquePath v z).support →
      w ∈ hT.sector r v := fun {z} hz hzw ↦ by
    have hrw := hT.uniquePath_append_of_mem_support hz ▸
      (Walk.mem_support_append_iff _ _).mpr (Or.inr hzw)
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support hzw
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support hrw
    have := hT.isAncestor_iff_dist_add_dist_eq.mp hz
    rw [hT.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq]; omega
  let q : T.Walk x y := (hT.uniquePath x v).append (hT.uniquePath v y)
  have hbp := q.support_bypass_subset_support ((hT.uniquePath_eq_of_isPath q.bypass_isPath) ▸ hw)
  rcases (Walk.mem_support_append_iff _ _).mp hbp with hwx | hwy
  · rw [← hT.uniquePath_reverse v x, Walk.support_reverse, List.mem_reverse] at hwx
    exact hroot hx hwx
  · exact hroot hy hwy

private lemma length_walk_induce {s : Set V} {a b : V} (w : T.Walk a b)
    (hw : ∀ x ∈ w.support, x ∈ s) : (w.induce s hw).length = w.length := by
  induction w with | nil => rfl | cons _ _ ih => simp [ih]

/-- The induced graph on any rooted sector `hT.sector r v` is a tree. -/
theorem isTree_induce_sector (hT : T.IsTree) (r v : V) :
    (T.induce (hT.sector r v)).IsTree :=
  have : Nonempty (hT.sector r v) := ⟨⟨v, hT.self_mem_sector r v⟩⟩
  ⟨⟨fun x y ↦ ⟨(hT.uniquePath x.1 y.1).induce (hT.sector r v) fun _ hw ↦
    mem_sector_of_mem_uniquePath hT x.2 y.2 hw⟩⟩, hT.isAcyclic.induce _⟩

/-- Distances inside `T.induce (hT.sector r v)` coincide with distances in `T`. -/
theorem dist_induce_sector (hT : T.IsTree) (r v : V) (x y : hT.sector r v) :
    (T.induce (hT.sector r v)).dist x y = T.dist x.1 y.1 := by
  refine le_antisymm ?_ ?_
  · exact ((length_walk_induce _ _).trans (hT.uniquePath_length_eq_dist x.1 y.1)) ▸
      dist_le ((hT.uniquePath x.1 y.1).induce (hT.sector r v) fun _ hw ↦
        mem_sector_of_mem_uniquePath hT x.2 y.2 hw)
  · obtain ⟨q, hq⟩ := (isTree_induce_sector hT r v).connected.exists_walk_length_eq_dist x y
    rw [← hq, ← q.length_map (Embedding.induce (G := T) (hT.sector r v)).toHom]; exact dist_le _

/-- Ancestor relation inside `T.induce (hT.sector r v)` coincides with that in `T`. -/
theorem isAncestor_induce_sector_iff (hT : T.IsTree) {r v : V}
    {x y : hT.sector r v} :
    (isTree_induce_sector hT r v).IsAncestor ⟨v, hT.self_mem_sector r v⟩ x y ↔
      hT.IsAncestor r x.1 y.1 := by
  rw [(isTree_induce_sector hT r v).isAncestor_iff_dist_add_dist_eq,
    hT.isAncestor_iff_dist_add_dist_eq]; simp only [dist_induce_sector]
  have := hT.isAncestor_iff_dist_add_dist_eq.mp x.2
  have := hT.isAncestor_iff_dist_add_dist_eq.mp y.2; omega

/-- Child relation inside `T.induce (hT.sector r v)` coincides with that in `T`. -/
theorem isChild_induce_sector_iff (hT : T.IsTree) {r v : V}
    {x y : hT.sector r v} :
    (isTree_induce_sector hT r v).IsChild ⟨v, hT.self_mem_sector r v⟩ x y ↔
      hT.IsChild r x.1 y.1 := by
  rw [(isTree_induce_sector hT r v).isChild_def, hT.isChild_def, induce_adj,
    isAncestor_induce_sector_iff]

/-- Rooted-leaf predicate inside `T.induce (hT.sector r v)` coincides with that in `T`. -/
theorem isRootedLeaf_induce_sector_iff (hT : T.IsTree) {r v : V}
    {x : hT.sector r v} :
    IsRootedLeaf (isTree_induce_sector hT r v) ⟨v, hT.self_mem_sector r v⟩ x ↔
      IsRootedLeaf hT r x.1 := by
  rw [isRootedLeaf_iff, isRootedLeaf_iff]
  exact ⟨fun h w hw ↦ h ⟨w, hT.isAncestor_trans x.2 hw.isAncestor⟩
      (isChild_induce_sector_iff hT |>.mpr hw),
    fun h y hy ↦ h y.1 (isChild_induce_sector_iff hT |>.mp hy)⟩

/-- Protection numbers inside `T.induce (hT.sector r v)` coincide with those in `T`. -/
theorem protectionNumber_induce_sector (hT : T.IsTree) [Fintype V] (r v : V)
    [Fintype (hT.sector r v)] (x : hT.sector r v) :
    protectionNumber (isTree_induce_sector hT r v) ⟨v, hT.self_mem_sector r v⟩ x =
      protectionNumber hT r x.1 := by
  let hS := isTree_induce_sector hT r v; let rv : hT.sector r v := ⟨v, hT.self_mem_sector r v⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu, hdist⟩ := exists_leaf_dist_eq_protectionNumber hT r x.1
    rw [mem_leafDescendants_iff] at hu
    have hu_mem : ⟨u, hT.isAncestor_trans x.2 hu.1⟩ ∈ leafDescendants hS rv x := by
      rw [mem_leafDescendants_iff, IsTree.mem_sector_iff, isAncestor_induce_sector_iff,
        isRootedLeaf_induce_sector_iff]; exact hu
    have hle := protectionNumber_le_dist hS hu_mem; rwa [dist_induce_sector, hdist] at hle
  · obtain ⟨u, hu, hdist⟩ := exists_leaf_dist_eq_protectionNumber hS rv x
    rw [mem_leafDescendants_iff, IsTree.mem_sector_iff, isAncestor_induce_sector_iff,
      isRootedLeaf_induce_sector_iff] at hu
    have hle := protectionNumber_le_dist hT ((mem_leafDescendants_iff hT).mpr hu)
    rwa [← dist_induce_sector hT r v u x, hdist] at hle

/-- Lower-bound rank transfer from child step inequalities. -/
theorem le_protectionNumber_of_step_le (hT : T.IsTree) [Fintype V] (r : V) (g : V → ℕ)
    (hleaf : ∀ v, IsRootedLeaf hT r v → g v = 0)
    (hstep : ∀ v, ¬IsRootedLeaf hT r v → ∀ c ∈ hT.children r v, g v ≤ 1 + g c) :
    ∀ v, g v ≤ protectionNumber hT r v := by
  classical
  have haux : ∀ n : ℕ, ∀ v : V, protectionNumber hT r v = n → g v ≤ n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv; by_cases hl : IsRootedLeaf hT r v
      · rw [hleaf v hl]; exact Nat.zero_le _
      · obtain ⟨w, hw⟩ := not_forall.mp (mt (isRootedLeaf_iff hT).mpr hl)
        have hne : (hT.childrenFinset r v).Nonempty :=
          ⟨w, (hT.mem_childrenFinset_iff).mpr (not_not.mp hw)⟩
        rw [protectionNumber_eq_one_add_inf'_children hT hne] at hv
        obtain ⟨c, hc_mem, _⟩ := Finset.exists_mem_eq_inf' hne (fun c ↦ protectionNumber hT r c)
        have := ih (protectionNumber hT r c) (by omega) c rfl
        have := hstep v hl c ((hT.mem_childrenFinset_iff).mp hc_mem); omega
  exact fun v ↦ haux (protectionNumber hT r v) v rfl

/-- Upper-bound rank transfer from witnessing child step bounds. -/
theorem protectionNumber_le_of_step_ge (hT : T.IsTree) [Fintype V] (r : V) (g : V → ℕ)
    (hstep : ∀ v, ¬IsRootedLeaf hT r v → ∃ c ∈ hT.children r v, 1 + g c ≤ g v) :
    ∀ v, protectionNumber hT r v ≤ g v := by
  classical
  have haux : ∀ n : ℕ, ∀ v : V, g v = n → protectionNumber hT r v ≤ n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv; by_cases hl : IsRootedLeaf hT r v
      · rw [(protectionNumber_eq_zero_iff hT).mpr hl]; exact Nat.zero_le _
      · obtain ⟨c, hc_mem, hc_le⟩ := hstep v hl
        have := ih (g c) (by omega) c rfl
        have hcm : c ∈ hT.childrenFinset r v := (hT.mem_childrenFinset_iff).mpr hc_mem
        rw [protectionNumber_eq_one_add_inf'_children hT ⟨c, hcm⟩]
        have := Finset.inf'_le (fun x ↦ protectionNumber hT r x) hcm; omega
  exact fun v ↦ haux (g v) v rfl

/-- Exact rank-transfer principle combining lower and upper child step bounds. -/
theorem protectionNumber_eq_of_step_eq (hT : T.IsTree) [Fintype V] (r : V) (g : V → ℕ)
    (hleaf : ∀ v, IsRootedLeaf hT r v → g v = 0)
    (hle : ∀ v, ¬IsRootedLeaf hT r v → ∀ c ∈ hT.children r v, g v ≤ 1 + g c)
    (hge : ∀ v, ¬IsRootedLeaf hT r v → ∃ c ∈ hT.children r v, 1 + g c ≤ g v) :
    ∀ v, protectionNumber hT r v = g v :=
  fun v ↦ le_antisymm (protectionNumber_le_of_step_ge hT r g hge v)
    (le_protectionNumber_of_step_le hT r g hleaf hle v)

/-- The *security* of `(T, r)`, defined as the sum of protection numbers over all vertices. -/
noncomputable def security (hT : T.IsTree) [Fintype V] (r : V) : ℕ :=
  ∑ v : V, protectionNumber hT r v

theorem security_def (hT : T.IsTree) [Fintype V] (r : V) :
    security hT r = ∑ v : V, protectionNumber hT r v := by rfl

/-- Graph isomorphisms preserve `security`. -/
theorem iso_security_eq [Fintype V] [Fintype W] (e : T ≃g T') (hT : T.IsTree) (r : V) :
    security (e.isTree_iff.mp hT) (e r) = security hT r :=
  (Fintype.sum_equiv e.toEquiv (fun v ↦ protectionNumber hT r v)
    (fun w ↦ protectionNumber (e.isTree_iff.mp hT) (e r) w)
    (fun v ↦ (iso_protectionNumber_eq e hT r v).symm)).symm

/-- A `1`-vertex rooted tree has security `0`. -/
theorem security_eq_zero_of_subsingleton (hT : T.IsTree) [Fintype V] [Subsingleton V] (r : V) :
    security hT r = 0 :=
  Finset.sum_eq_zero fun v _ ↦ by
    rw [protectionNumber_eq_zero_iff, isRootedLeaf_iff]
    exact fun w hw ↦ hw.ne (Subsingleton.elim v w)

/-- A vertex `v` is *`l`-protected* in `(T, r)` if its protection number is at least `l`. -/
def IsProtected (hT : T.IsTree) [Fintype V] (r : V) (l : ℕ) (v : V) : Prop :=
  l ≤ protectionNumber hT r v

theorem isProtected_def (hT : T.IsTree) [Fintype V] (r : V) (l : ℕ) (v : V) :
    IsProtected hT r l v ↔ l ≤ protectionNumber hT r v := Iff.rfl

@[simp, grind =] theorem isProtected_iff (hT : T.IsTree) [Fintype V] {r : V} {l : ℕ} {v : V} :
    IsProtected hT r l v ↔ l ≤ protectionNumber hT r v := Iff.rfl

/-- The number of `l`-protected vertices in `(T, r)`. -/
noncomputable def numProtected (hT : T.IsTree) [Fintype V] (r : V) (l : ℕ) : ℕ :=
  (Set.toFinite {v : V | IsProtected hT r l v}).toFinset.card

theorem numProtected_def (hT : T.IsTree) [Fintype V] (r : V) (l : ℕ) :
    numProtected hT r l = (Set.toFinite {v : V | IsProtected hT r l v}).toFinset.card := by rfl

/-- Graph isomorphisms preserve `numProtected`. -/
theorem iso_numProtected_eq [Fintype V] [Fintype W] (e : T ≃g T') (hT : T.IsTree) (r : V)
    (l : ℕ) : numProtected (e.isTree_iff.mp hT) (e r) l = numProtected hT r l := by
  refine Finset.card_bij (fun w _ ↦ e.symm w) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ e.symm.injective h) (fun v hv ↦ ⟨e v, ?_, e.symm_apply_apply v⟩)
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, isProtected_iff] at hw ⊢
    rwa [← iso_protectionNumber_eq e hT r (e.symm w), e.apply_symm_apply]
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, isProtected_iff] at hv ⊢
    rwa [iso_protectionNumber_eq e hT r v]

/-- Security equals the sum of `numProtected hT r l` for `1 ≤ l ≤ Fintype.card V`. -/
theorem security_eq_sum_numProtected (hT : T.IsTree) [Fintype V] (r : V) :
    security hT r = ∑ l ∈ Finset.Icc 1 (Fintype.card V), numProtected hT r l := by
  classical
  have hnum : ∀ l : ℕ, numProtected hT r l = ∑ v : V, if IsProtected hT r l v then 1 else 0 :=
    fun l ↦ by
      have hset : (Set.toFinite {v : V | IsProtected hT r l v}).toFinset =
          Finset.univ.filter (fun v ↦ IsProtected hT r l v) := by ext v; simp
      rw [numProtected_def, hset, Finset.card_filter]
  simp_rw [hnum, Finset.sum_comm (s := Finset.Icc 1 (Fintype.card V)) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  obtain ⟨u, -, hdist⟩ := exists_leaf_dist_eq_protectionNumber hT r v
  have hlen := (hT.uniquePath_isPath v u).support_nodup.length_le_card
  rw [Walk.length_support, hT.uniquePath_length_eq_dist, T.dist_comm (u := v) (v := u),
    hdist] at hlen
  have hle : protectionNumber hT r v ≤ Fintype.card V := by omega
  rw [← Finset.card_filter]
  have hflt : (Finset.Icc 1 (Fintype.card V)).filter (fun l ↦ IsProtected hT r l v) =
      Finset.Icc 1 (protectionNumber hT r v) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_Icc, isProtected_iff]; omega
  rw [hflt, Nat.card_Icc]; omega

end ProtectionAndSecurity

/-! ### 3. Proper Binary Trees and Perfect Binary Tree Invariants -/

section ProperBinaryTrees

variable {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}

/-- A simple graph `T` rooted at `r` is a *proper binary tree* if it is a rooted full `2`-ary
tree (every vertex has either `0` or `2` children). -/
def IsProperBinaryTree (T : SimpleGraph V) (r : V) : Prop := T.IsRootedFullKaryTree r 2

theorem isProperBinaryTree_def (T : SimpleGraph V) (r : V) :
    IsProperBinaryTree T r = T.IsRootedFullKaryTree r 2 := by rfl

@[simp, grind =] theorem isProperBinaryTree_iff {T : SimpleGraph V} {r : V} :
    IsProperBinaryTree T r ↔ T.IsRootedFullKaryTree r 2 := Iff.rfl

/-- Every proper binary tree is a rooted full `2`-ary tree. -/
theorem IsProperBinaryTree.isRootedFullKaryTree {r : V} (hT : IsProperBinaryTree T r) :
    T.IsRootedFullKaryTree r 2 :=
  isProperBinaryTree_iff.mp hT

/-- Every proper binary tree is a tree. -/
theorem IsProperBinaryTree.isTree {r : V} (hT : IsProperBinaryTree T r) : T.IsTree :=
  hT.isRootedFullKaryTree.isTree

/-- Graph isomorphisms preserve and reflect proper binary trees. -/
theorem iso_isProperBinaryTree_iff (e : T ≃g T') {r : V} :
    IsProperBinaryTree T r ↔ IsProperBinaryTree T' (e r) :=
  e.isRootedFullKaryTree_iff

/-- Every internal vertex of a proper binary tree has two distinct children `{c₁, c₂}`. -/
theorem exists_children_pair_of_not_isRootedLeaf {r v : V}
    (hT : IsProperBinaryTree T r) (hv : ¬IsRootedLeaf hT.isTree r v) :
    ∃ c₁ c₂ : V, c₁ ≠ c₂ ∧ hT.isTree.children r v = {c₁, c₂} := by
  classical
  obtain ⟨hTree, hfull⟩ := hT.isRootedFullKaryTree
  rcases hfull v with hempty | ⟨hfin, hncard⟩
  · exact (hv hempty).elim
  · rw [Set.ncard_eq_toFinset_card _ hfin] at hncard
    obtain ⟨c₁, c₂, hne, hfin_eq⟩ := Finset.card_eq_two.mp hncard
    exact ⟨c₁, c₂, hne, by rw [← hfin.coe_toFinset, hfin_eq]; simp⟩

/-- Every rooted sector of a rooted full `k`-ary tree is again a rooted full `k`-ary tree. -/
theorem isRootedFullKaryTree_induce_sector {r : V} {k : ℕ}
    (hT : T.IsRootedFullKaryTree r k) (v : V) :
    (T.induce (hT.isTree.sector r v)).IsRootedFullKaryTree
      ⟨v, hT.isTree.self_mem_sector r v⟩ k := by
  obtain ⟨hTree, hfull⟩ := hT
  let hS := isTree_induce_sector hTree r v
  let rv : hTree.sector r v := ⟨v, hTree.self_mem_sector r v⟩
  refine ⟨hS, fun x ↦ ?_⟩
  have himg : Subtype.val '' hS.children rv x = hTree.children r x.1 := by
    ext w; simp only [Set.mem_image, IsTree.mem_children_iff, Subtype.exists]
    exact ⟨fun ⟨_, _, hxy, rfl⟩ ↦ (isChild_induce_sector_iff hTree).mp hxy,
      fun hxw ↦ ⟨w, hTree.isAncestor_trans x.2 hxw.isAncestor,
        (isChild_induce_sector_iff hTree).mpr hxw, rfl⟩⟩
  rcases hfull x.1 with hempty | ⟨hfin, hncard⟩
  · exact Or.inl (by rw [← Set.image_eq_empty (f := Subtype.val), himg, hempty])
  · refine Or.inr ⟨Set.Finite.of_finite_image (himg ▸ hfin) Subtype.val_injective.injOn, ?_⟩
    rw [← Set.ncard_image_of_injective (hS.children rv x) Subtype.val_injective, himg, hncard]

/-- Every rooted sector of a proper binary tree is a proper binary tree. -/
theorem isProperBinaryTree_induce_sector {r : V} (hT : IsProperBinaryTree T r) (v : V) :
    IsProperBinaryTree (T.induce (hT.isTree.sector r v)) ⟨v, hT.isTree.self_mem_sector r v⟩ :=
  isRootedFullKaryTree_induce_sector hT.isRootedFullKaryTree v

/-- In any finite proper binary tree, `|V| = 2 * numRootedLeaves - 1`. -/
theorem card_eq_two_mul_numRootedLeaves_sub_one [Fintype V] {r : V}
    (hT : IsProperBinaryTree T r) :
    Fintype.card V = 2 * numRootedLeaves hT.isTree r - 1 := by
  classical
  have hL_ge := one_le_numRootedLeaves hT.isTree r
  have hL_le : numRootedLeaves hT.isTree r ≤ Fintype.card V := by
    rw [numRootedLeaves_def, ← Finset.card_univ]; exact Finset.card_le_univ _
  by_cases hcard : Fintype.card V ≤ 1
  · have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩; omega
  · have hcard2 : 2 ≤ Fintype.card V := by omega
    let hTree := hT.isTree; have hfull := hT.isRootedFullKaryTree.2
    have hdeg_r : T.degree r = 2 := by
      have hlt : 1 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
      obtain ⟨w, -, hw⟩ := Finset.exists_mem_ne hlt r
      obtain ⟨c, ⟨hrc, _⟩, -⟩ := (hTree.mem_sector_ne_iff_existsUnique_child (o := r) (u := r)
        (v := w)).mp ⟨hTree.isAncestor_root r w, hw⟩
      have hr_ne : (hTree.children r r).Nonempty := ⟨c, hrc⟩
      have hnc : (hTree.children r r).ncard = 2 := ((hfull r).resolve_left hr_ne.ne_empty).2
      rw [degree_root_eq_card_childrenFinset hTree r, ← hnc,
        Set.ncard_eq_toFinset_card _ (hTree.finite_children r r)]
      congr 1
    have hpt : ∀ v : V, T.degree v + (if v = r then 1 else 0) +
        (if IsRootedLeaf hTree r v then 2 else 0) = 3 := fun v ↦ by
      by_cases hv : v = r
      · subst v
        have hnot : ¬IsRootedLeaf hTree r r := by
          rw [isRootedLeaf_iff_degree_eq_one_of_fullKary hT.isRootedFullKaryTree (by omega) hcard2]
          omega
        simp only [↓reduceIte, hdeg_r, hnot]
      · by_cases hl : IsRootedLeaf hTree r v
        · simp only [hv, ↓reduceIte, add_zero, hl,
            (isRootedLeaf_iff_degree_eq_one_of_ne_root hTree hv).mp hl]
        · have hnc : (hTree.children r v).ncard = 2 := ((hfull v).resolve_left hl).2
          have hch_card : (hTree.childrenFinset r v).card = 2 := by
            rw [← hnc, Set.ncard_eq_toFinset_card _ (hTree.finite_children r v)]; congr 1
          have hdeg := degree_eq_one_add_card_childrenFinset hTree hv
          rw [hch_card] at hdeg; simp only [hv, ↓reduceIte, add_zero, hl]; omega
    have hsum : ∑ v : V, (T.degree v + (if v = r then 1 else 0) +
        (if IsRootedLeaf hTree r v then 2 else 0)) = 3 * Fintype.card V := by
      rw [Finset.sum_congr rfl fun v _ ↦ hpt v, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_comm]
    have hleaf_sum : ∑ v : V, (if IsRootedLeaf hTree r v then 2 else 0) =
        2 * numRootedLeaves hTree r := by
      have hset : Finset.univ.filter (fun v : V ↦ IsRootedLeaf hTree r v) =
          rootedLeaves hTree r := by ext v; simp
      rw [← Finset.sum_filter, Finset.sum_const, hset, ← numRootedLeaves_def, smul_eq_mul,
        mul_comm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      T.sum_degrees_eq_twice_card_edges, hleaf_sum] at hsum
    simp only [Finset.mem_univ, ↓reduceIte] at hsum
    have := hTree.card_edgeFinset; omega


end ProperBinaryTrees

end Papers.arxiv_2411_19188
