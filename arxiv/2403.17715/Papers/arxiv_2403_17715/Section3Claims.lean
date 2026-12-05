module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarula Chang, Jianxi Li, Yirong Zheng, "A
   characterization on trees $T$ with $m(T, \lambda)=p(T)-2$", arXiv:2403.17715,
   https://arxiv.org/abs/2403.17715. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17715.Defs
public import Papers.arxiv_2403_17715.IntroBounds
public import Papers.arxiv_2403_17715.Preliminaries

/-!
# Section 3 Structural Identities and Claims 1–3 for `arXiv:2403.17715v1`

This module formalizes the tree vertex-deletion component bijection, the leaf-degree excess and
major-vertex existence theorems, and Claims 1, 2, and 3 (in its sound Parter-vertex repaired form)
from Section 3 (`p-2-0325.tex:540-608`) of Sarula Chang, Jianxi Li, and Yirong Zheng,
*"A characterization on trees $T$ with $m(T, \lambda)=p(T)-2$"* (`arXiv:2403.17715v1`):

- **Bijection between neighbors of $w$ and connected components of $T - w$, and pendant-count
  branch decomposition (`p-2-0325.tex:500-501, 515-517, 533`)**:
  `neighborFinsetEquivConnectedComponent`, `card_connectedComponent_deleteVertex_eq_degree`,
  `numComponents_deleteVertex_eq_degree`, `exists_ne_connectedComponent_of_two_le_degree`,
  `exists_ne_ne_connectedComponent_of_isMajorVertex`,
  `pendantCount_eq_sum_of_forall_attachesAtPendant`, and
  `pendantCount_eq_sum_add_one_of_attachesAtNonPendant`.
- **Tree degree-sum leaf identity and existence of major vertices (`p-2-0325.tex:394, 456, 543`)**:
  `pendantCount_eq_two_add_sum_degree_sub_two`,
  `pendantCount_eq_two_of_isTree_of_majorCount_eq_zero`,
  `pendantCount_eq_two_iff_majorCount_eq_zero_of_isTree`,
  `isPathGraph_of_isTree_of_majorCount_eq_zero`, `majorCount_le_pendantCount_sub_two_of_isTree`,
  `claim1_majorCount_pos`, `claim1_exists_isMajorVertex`, `exists_peripheral_isMajorVertex`,
  `claim1_deleteVertex_eigenvalueMultiplicity_pos`, and `claim1_isEigenvalue_deleteVertex`.
- **Claim 2 (`p-2-0325.tex:549-569`) and repaired Claim 3 (`p-2-0325.tex:571-583`)**:
  `claim2_of_deleteVertex_multiplicity_ge`, `claim2_component_eigenvalueMultiplicity_bounds`,
  `claim2`, `claim3_repaired_of_parter_vertex`, `claim3_repaired_of_parter_vertex_of_eq`, and
  `forall_component_eigenvalueMultiplicity_eq_pendantCount_sub_one_of_nonPendant`.
-/

public section

namespace Papers.arxiv_2403_17715

open SimpleGraph
open scoped Papers.arxiv_2403_17715

universe u

/-! ### 1. Bijection Between Neighbors of `w` and Connected Components of `T - w` -/

section NeighborComponentBijection

variable {V : Type u}

/-- For a tree `T`, a vertex `w : V`, and a connected component `C` of `deleteVertex T w`, the
unique neighbor of `w` lying in `C`. -/
noncomputable def uniqueNeighborInComponent {T : SimpleGraph V} (hT : T.IsTree) (w : V)
    (C : (deleteVertex T w).ConnectedComponent) : C :=
  (existsUnique_neighbor_in_component_of_isTree hT w C).choose

theorem uniqueNeighborInComponent_adj {T : SimpleGraph V} (hT : T.IsTree) (w : V)
    (C : (deleteVertex T w).ConnectedComponent) :
    T.Adj w (uniqueNeighborInComponent hT w C).1.1 :=
  (existsUnique_neighbor_in_component_of_isTree hT w C).choose_spec.1

theorem uniqueNeighborInComponent_unique {T : SimpleGraph V} (hT : T.IsTree) (w : V)
    (C : (deleteVertex T w).ConnectedComponent) (u : C) (hadj : T.Adj w u.1.1) :
    u = uniqueNeighborInComponent hT w C :=
  (existsUnique_neighbor_in_component_of_isTree hT w C).choose_spec.2 u hadj

/-- In a finite tree `T`, the neighbors of a vertex `w` correspond bijectively to the connected
components of `deleteVertex T w` (`p-2-0325.tex:367-368, 400, 481-482, 550-553`). -/
noncomputable def neighborFinsetEquivConnectedComponent [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (w : V) :
    T.neighborFinset w ≃ (deleteVertex T w).ConnectedComponent where
  toFun u :=
    (deleteVertex T w).connectedComponentMk
      ⟨u.1, (T.ne_of_adj ((T.mem_neighborFinset w u.1).mp u.2)).symm⟩
  invFun C :=
    ⟨(uniqueNeighborInComponent hT w C).1.1,
      (T.mem_neighborFinset w _).mpr (uniqueNeighborInComponent_adj hT w C)⟩
  left_inv u := by
    have hadj : T.Adj w u.1 := (T.mem_neighborFinset w u.1).mp u.2
    let u' : {v : V // v ≠ w} := ⟨u.1, (T.ne_of_adj hadj).symm⟩
    let C : (deleteVertex T w).ConnectedComponent := (deleteVertex T w).connectedComponentMk u'
    have huC : (⟨u', ConnectedComponent.connectedComponentMk_mem⟩ : C) =
        uniqueNeighborInComponent hT w C :=
      uniqueNeighborInComponent_unique hT w C ⟨u', ConnectedComponent.connectedComponentMk_mem⟩ hadj
    ext
    exact (congrArg (fun x : C ↦ x.1.1) huC).symm
  right_inv C := by
    let u : C := uniqueNeighborInComponent hT w C
    exact (C.mem_supp_iff u.1).mp u.2

@[simp]
theorem neighborFinsetEquivConnectedComponent_apply [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (w : V)
    (u : T.neighborFinset w) :
    neighborFinsetEquivConnectedComponent hT w u =
      (deleteVertex T w).connectedComponentMk
        ⟨u.1, (T.ne_of_adj ((T.mem_neighborFinset w u.1).mp u.2)).symm⟩ := by
  rfl

@[simp]
theorem neighborFinsetEquivConnectedComponent_symm_coe [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (w : V)
    (C : (deleteVertex T w).ConnectedComponent) :
    ((neighborFinsetEquivConnectedComponent hT w).symm C : V) =
      (uniqueNeighborInComponent hT w C).1.1 := by
  rfl

/-- For any vertex `w` of a finite tree `T`, the number of connected components of `T - w` equals
the degree of `w` in `T`. -/
theorem card_connectedComponent_deleteVertex_eq_degree [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (w : V) :
    Fintype.card (deleteVertex T w).ConnectedComponent = T.degree w := by
  rw [← Fintype.card_congr (neighborFinsetEquivConnectedComponent hT w), Fintype.card_coe,
    T.card_neighborFinset_eq_degree]

/-- For any vertex `w` of a finite tree `T`, `numComponents (deleteVertex T w) = T.degree w`. -/
theorem numComponents_deleteVertex_eq_degree [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (w : V) :
    numComponents (deleteVertex T w) = T.degree w := by
  classical
  rw [numComponents_eq_card, card_connectedComponent_deleteVertex_eq_degree hT w]

end NeighborComponentBijection

/-! ### 2. Pendant-Count Branch Decomposition Across Components of `T - w` -/

section PendantCountDecomposition

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- If `2 ≤ T.degree w` in a tree `T`, then for every component `C₁` of `deleteVertex T w` there is
a distinct component `C₂ ≠ C₁`. -/
theorem exists_ne_connectedComponent_of_two_le_degree {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {w : V} (hw : 2 ≤ T.degree w)
    (C₁ : (deleteVertex T w).ConnectedComponent) :
    ∃ C₂ : (deleteVertex T w).ConnectedComponent, C₂ ≠ C₁ := by
  classical
  have hcard : 1 < Fintype.card (deleteVertex T w).ConnectedComponent := by
    rw [card_connectedComponent_deleteVertex_eq_degree hT w]
    omega
  have : Nontrivial (deleteVertex T w).ConnectedComponent :=
    Fintype.one_lt_card_iff_nontrivial.mp hcard
  exact exists_ne C₁

omit [Fintype V] [DecidableEq V] in
/-- If `w` is a major vertex of a tree `T` and `C₁, C₂` are two components of `deleteVertex T w`,
there exists a third component `C₃` distinct from both `C₁` and `C₂`. -/
theorem exists_ne_ne_connectedComponent_of_isMajorVertex [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {w : V} (hw : IsMajorVertex T w)
    (C₁ C₂ : (deleteVertex T w).ConnectedComponent) :
    ∃ C₃ : (deleteVertex T w).ConnectedComponent, C₃ ≠ C₁ ∧ C₃ ≠ C₂ := by
  classical
  cases nonempty_fintype V
  rw [isMajorVertex_iff] at hw
  have hcard : 3 ≤ Fintype.card (deleteVertex T w).ConnectedComponent := by
    rw [card_connectedComponent_deleteVertex_eq_degree hT w]
    exact hw
  have hlt : ({C₁, C₂} : Finset (deleteVertex T w).ConnectedComponent).card <
      (Finset.univ : Finset (deleteVertex T w).ConnectedComponent).card := by
    have hle := Finset.card_le_two (a := C₁) (b := C₂)
    rw [Finset.card_univ]
    omega
  obtain ⟨C₃, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  exact ⟨C₃, hnot.1, hnot.2⟩

/-- For any vertex `x : C` of a component `C` of `deleteVertex T w`, the neighbors of `x` in
`C.toSimpleGraph` map bijectively onto `(T.neighborFinset x.1.1).erase w`. -/
private lemma map_neighborFinset_toSimpleGraph_eq_erase {T : SimpleGraph V} [DecidableRel T.Adj]
    (w : V) (C : (deleteVertex T w).ConnectedComponent) (x : C) :
    (C.toSimpleGraph.neighborFinset x).map
        ⟨fun y : C ↦ y.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩ =
      (T.neighborFinset x.1.1).erase w := by
  ext v
  simp only [Finset.mem_map, mem_neighborFinset, Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨y, hadj, rfl⟩
    have hadjT : T.Adj x.1.1 y.1.1 := (deleteVertex_adj T w x.1 y.1).mp hadj
    exact ⟨y.1.2, hadjT⟩
  · rintro ⟨hvw, hadj⟩
    have hadj' : (deleteVertex T w).Adj x.1 ⟨v, hvw⟩ :=
      (deleteVertex_adj T w x.1 ⟨v, hvw⟩).mpr hadj
    have hvC : (⟨v, hvw⟩ : {z : V // z ≠ w}) ∈ C := C.mem_supp_of_adj_mem_supp x.2 hadj'
    exact ⟨⟨⟨v, hvw⟩, hvC⟩, hadj', rfl⟩

/-- If `x : C` is not adjacent to `w` in `T`, then `T.degree x.1.1 = C.toSimpleGraph.degree x`. -/
private lemma degree_eq_degree_toSimpleGraph_of_not_adj {T : SimpleGraph V} [DecidableRel T.Adj]
    (w : V) (C : (deleteVertex T w).ConnectedComponent) (x : C) (hnot : ¬ T.Adj w x.1.1) :
    T.degree x.1.1 = C.toSimpleGraph.degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← Finset.card_map ⟨fun y : C ↦ y.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩,
    map_neighborFinset_toSimpleGraph_eq_erase]
  have hnotMem : w ∉ T.neighborFinset x.1.1 := by
    rw [mem_neighborFinset, T.adj_comm]
    exact hnot
  rw [Finset.erase_eq_of_notMem hnotMem]

/-- If `x : C` is adjacent to `w` in `T`, then `T.degree x.1.1 = C.toSimpleGraph.degree x + 1`. -/
private lemma degree_eq_degree_toSimpleGraph_add_one_of_adj {T : SimpleGraph V}
    [DecidableRel T.Adj] (w : V) (C : (deleteVertex T w).ConnectedComponent) (x : C)
    (hadj : T.Adj w x.1.1) :
    T.degree x.1.1 = C.toSimpleGraph.degree x + 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← Finset.card_map ⟨fun y : C ↦ y.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩,
    map_neighborFinset_toSimpleGraph_eq_erase]
  have hMem : w ∈ T.neighborFinset x.1.1 := by
    rw [mem_neighborFinset, T.adj_comm]
    exact hadj
  exact (Finset.card_erase_add_one hMem).symm

/-- Equivalence partitioning the degree-1 vertices of `T` across the connected components of
`deleteVertex T w` when `T.degree w ≠ 1`. -/
private def degreeOneEquivSigmaComponent {T : SimpleGraph V} [DecidableRel T.Adj]
    {w : V} (hw : T.degree w ≠ 1) :
    {v : V // T.degree v = 1} ≃
      Σ C : (deleteVertex T w).ConnectedComponent, {x : C // T.degree x.1.1 = 1} where
  toFun v :=
    let hvw : v.1 ≠ w := fun h ↦ hw (h ▸ v.2)
    let u : {z : V // z ≠ w} := ⟨v.1, hvw⟩
    ⟨(deleteVertex T w).connectedComponentMk u,
      ⟨⟨u, ConnectedComponent.connectedComponentMk_mem⟩, v.2⟩⟩
  invFun p := ⟨p.2.1.1.1, p.2.2⟩
  left_inv v := by
    ext
    rfl
  right_inv p := by
    rcases p with ⟨C, ⟨⟨u, huC⟩, hdeg⟩⟩
    have hC : (deleteVertex T w).connectedComponentMk u = C := (C.mem_supp_iff u).mp huC
    subst hC
    rfl

/-- If `2 ≤ T.degree w`, `pendantCount T` equals the sum over components `C` of `deleteVertex T w`
of the number of vertices `x : C` with `T.degree x.1.1 = 1`. -/
private lemma pendantCount_eq_sum_card_filter_degree_eq_one {T : SimpleGraph V}
    [DecidableRel T.Adj] {w : V} (hw : 2 ≤ T.degree w) :
    pendantCount T =
      ∑ C : (deleteVertex T w).ConnectedComponent,
        (Finset.univ.filter fun x : C ↦ T.degree x.1.1 = 1).card := by
  have hcard : 2 ≤ Fintype.card V := by
    have hlt := T.degree_lt_card_verts w
    omega
  have hw1 : T.degree w ≠ 1 := by omega
  rw [pendantCount_of_two_le_card T hcard, ← Fintype.card_subtype,
    Fintype.card_congr (degreeOneEquivSigmaComponent hw1), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [Fintype.card_subtype]

/-- In a tree `T`, if `AttachesAtPendant T w C`, then the number of vertices of `C` that have
degree `1` in `T` is `pendantCount C.toSimpleGraph - 1`. -/
private lemma card_filter_degree_eq_one_of_attachesAtPendant {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (w : V)
    (C : (deleteVertex T w).ConnectedComponent) (hpend : AttachesAtPendant T w C) :
    (Finset.univ.filter fun x : C ↦ T.degree x.1.1 = 1).card =
      pendantCount C.toSimpleGraph - 1 := by
  obtain ⟨u, hu_adj, hunique⟩ := existsUnique_neighbor_in_component_of_isTree hT w C
  have hu_pend : IsPendantVertex C.toSimpleGraph u :=
    (attachesAtPendant_def T w C).mp hpend u hu_adj
  have hC_tree : C.toSimpleGraph.IsTree := isTree_connectedComponent_deleteVertex hT w C
  obtain ⟨x₀⟩ := hC_tree.connected.nonempty
  have hpos : 1 ≤ Fintype.card C := Fintype.card_pos_iff.mpr ⟨x₀⟩
  rcases eq_or_lt_of_le hpos with h1 | h2
  · rw [pendantCount_of_card_eq_one C.toSimpleGraph h1.symm]
    have : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
    have hdeg_u0 : C.toSimpleGraph.degree u = 0 := by
      have hlt := C.toSimpleGraph.degree_lt_card_verts u
      omega
    have hdeg_u1 : T.degree u.1.1 = 1 := by
      rw [degree_eq_degree_toSimpleGraph_add_one_of_adj w C u hu_adj, hdeg_u0]
    have hfilter : (Finset.univ.filter fun x : C ↦ T.degree x.1.1 = 1) = {u} := by
      ext x
      rw [Subsingleton.elim x u]
      simp [hdeg_u1]
    rw [hfilter, Finset.card_singleton]
  · have hu_deg : C.toSimpleGraph.degree u = 1 :=
      (isPendantVertex_iff_degree_eq_one_of_two_le_card C.toSimpleGraph h2 u).mp hu_pend
    have hu_Tdeg : T.degree u.1.1 = 2 := by
      rw [degree_eq_degree_toSimpleGraph_add_one_of_adj w C u hu_adj, hu_deg]
    have hfilter :
        (Finset.univ.filter fun x : C ↦ T.degree x.1.1 = 1) =
          (Finset.univ.filter fun x : C ↦ C.toSimpleGraph.degree x = 1).erase u := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hxu : x = u
      · subst hxu
        simp [hu_Tdeg]
      · have hnot : ¬ T.Adj w x.1.1 := fun hadj ↦ hxu (hunique x hadj)
        rw [degree_eq_degree_toSimpleGraph_of_not_adj w C x hnot]
        exact ⟨fun h ↦ ⟨hxu, h⟩, fun h ↦ h.2⟩
    have hu_mem : u ∈ Finset.univ.filter fun x : C ↦ C.toSimpleGraph.degree x = 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_deg⟩
    rw [hfilter, Finset.card_erase_of_mem hu_mem,
      pendantCount_of_two_le_card C.toSimpleGraph h2]

/-- In a tree `T`, if `AttachesAtNonPendant T w C`, then the number of vertices of `C` that have
degree `1` in `T` is `pendantCount C.toSimpleGraph`. -/
private lemma card_filter_degree_eq_one_of_attachesAtNonPendant {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (w : V)
    (C : (deleteVertex T w).ConnectedComponent) (hnon : AttachesAtNonPendant T w C) :
    (Finset.univ.filter fun x : C ↦ T.degree x.1.1 = 1).card =
      pendantCount C.toSimpleGraph := by
  obtain ⟨u, hu_adj, hunique⟩ := existsUnique_neighbor_in_component_of_isTree hT w C
  rw [attachesAtNonPendant_def] at hnon
  rcases hnon with ⟨u', hu'_adj, hu'_not_pend⟩
  have hu' : u' = u := hunique u' hu'_adj
  rw [hu'] at hu'_not_pend
  rw [isPendantVertex_iff_degree] at hu'_not_pend
  push Not at hu'_not_pend
  rcases hu'_not_pend with ⟨hu_deg_ne_one, hcard_ne_one⟩
  have hC_tree : C.toSimpleGraph.IsTree := isTree_connectedComponent_deleteVertex hT w C
  obtain ⟨x₀⟩ := hC_tree.connected.nonempty
  have hpos : 1 ≤ Fintype.card C := Fintype.card_pos_iff.mpr ⟨x₀⟩
  have h2 : 2 ≤ Fintype.card C := by omega
  have : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y, hyu⟩ := exists_ne u
  obtain ⟨p⟩ := hC_tree.connected.preconnected u y
  have hu_deg_pos : 1 ≤ C.toSimpleGraph.degree u := by
    cases p with
    | nil => exact (hyu rfl).elim
    | cons hadj _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (C.toSimpleGraph.mem_neighborFinset _ _).mpr hadj⟩
  have hu_Tdeg : 2 ≤ T.degree u.1.1 := by
    rw [degree_eq_degree_toSimpleGraph_add_one_of_adj w C u hu_adj]
    omega
  have hfilter :
      (Finset.univ.filter fun x : C ↦ T.degree x.1.1 = 1) =
        Finset.univ.filter fun x : C ↦ C.toSimpleGraph.degree x = 1 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxu : x = u
    · subst hxu
      omega
    · have hnot : ¬ T.Adj w x.1.1 := fun hadj ↦ hxu (hunique x hadj)
      rw [degree_eq_degree_toSimpleGraph_of_not_adj w C x hnot]
  rw [hfilter, pendantCount_of_two_le_card C.toSimpleGraph h2]

/-- If `w` is a vertex of a tree `T` with `2 ≤ T.degree w` such that every connected component `C`
of `deleteVertex T w` attaches to `w` at a pendant vertex of `C`, then
`pendantCount T = ∑ C, (pendantCount C.toSimpleGraph - 1)` (`p-2-0325.tex:500-501, 533`). -/
theorem pendantCount_eq_sum_of_forall_attachesAtPendant {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {w : V} (hw : 2 ≤ T.degree w)
    (hpend : ∀ C : (deleteVertex T w).ConnectedComponent, AttachesAtPendant T w C) :
    pendantCount T =
      ∑ C : (deleteVertex T w).ConnectedComponent, (pendantCount C.toSimpleGraph - 1) := by
  rw [pendantCount_eq_sum_card_filter_degree_eq_one hw]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  exact card_filter_degree_eq_one_of_attachesAtPendant hT w C (hpend C)

/-- If `w` is a vertex of a tree `T` with `2 ≤ T.degree w` such that one component `C₁` of
`deleteVertex T w` attaches to `w` at a non-pendant vertex of `C₁` and every other component
`C ≠ C₁` attaches at a pendant vertex of `C`, then
`pendantCount T = (∑ C, (pendantCount C.toSimpleGraph - 1)) + 1` (`p-2-0325.tex:515-517`). -/
theorem pendantCount_eq_sum_add_one_of_attachesAtNonPendant {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {w : V} (hw : 2 ≤ T.degree w)
    {C₁ : (deleteVertex T w).ConnectedComponent} (hnon : AttachesAtNonPendant T w C₁)
    (hpend : ∀ C : (deleteVertex T w).ConnectedComponent, C ≠ C₁ → AttachesAtPendant T w C) :
    pendantCount T =
      (∑ C : (deleteVertex T w).ConnectedComponent, (pendantCount C.toSimpleGraph - 1)) + 1 := by
  classical
  rw [pendantCount_eq_sum_card_filter_degree_eq_one hw,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ C₁),
    card_filter_degree_eq_one_of_attachesAtNonPendant hT w C₁ hnon]
  have hsum_erase :
      ∑ C ∈ Finset.univ.erase C₁,
          (Finset.univ.filter fun x : C ↦ T.degree x.1.1 = 1).card =
        ∑ C ∈ Finset.univ.erase C₁, (pendantCount C.toSimpleGraph - 1) := by
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    exact card_filter_degree_eq_one_of_attachesAtPendant hT w C
      (hpend C (Finset.mem_erase.mp hC).1)
  rw [hsum_erase]
  have hpC₁ : 2 ≤ pendantCount C₁.toSimpleGraph :=
    two_le_pendantCount_of_isTree (isTree_connectedComponent_deleteVertex hT w C₁)
  have htarget :=
    Finset.add_sum_erase Finset.univ (fun C : (deleteVertex T w).ConnectedComponent ↦
      pendantCount C.toSimpleGraph - 1) (Finset.mem_univ C₁)
  omega

private lemma pendantCount_sub_one_le_card_filter_degree_eq_one {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (w : V)
    (C : (deleteVertex T w).ConnectedComponent) :
    pendantCount C.toSimpleGraph - 1 ≤
      (Finset.univ.filter fun x : C ↦ T.degree x.1.1 = 1).card := by
  obtain ⟨u, hu_adj, hunique⟩ := existsUnique_neighbor_in_component_of_isTree hT w C
  obtain ⟨x₀⟩ := (isTree_connectedComponent_deleteVertex hT w C).connected.nonempty
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨x₀⟩)) with h1 | h2
  · rw [pendantCount_of_card_eq_one C.toSimpleGraph h1.symm]
    refine Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
    rw [degree_eq_degree_toSimpleGraph_add_one_of_adj w C u hu_adj]
    have := C.toSimpleGraph.degree_lt_card_verts u; omega
  · rw [pendantCount_of_two_le_card C.toSimpleGraph h2]
    refine (Finset.pred_card_le_card_erase (a := u)).trans (Finset.card_le_card fun x hx ↦ ?_)
    rw [Finset.mem_erase, Finset.mem_filter] at hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    rw [degree_eq_degree_toSimpleGraph_of_not_adj w C x fun hadj ↦ hx.1 (hunique x hadj)]
    exact hx.2.2

end PendantCountDecomposition

/-! ### 3. Tree Degree-Sum Leaf Identity and Claim 1 -/

section Claim1

variable {V : Type u}

/-- In a connected finite graph with at least `2` vertices, every vertex has degree at least `1`. -/
theorem one_le_degree_of_connected_of_two_le_card [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ G.degree v := by
  classical
  have h1 : 1 < Fintype.card V := by omega
  obtain ⟨u, huv⟩ := Fintype.exists_ne_of_one_lt_card h1 v
  obtain ⟨p⟩ := hG.preconnected v u
  cases p with
  | nil => exact (huv rfl).elim
  | cons hadj _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset v _).mpr hadj⟩

/-- Pointwise natural-number identity for positive vertex degrees:
`d + (if d = 1 then 1 else 0) = 2 + (d - 2)` whenever `1 ≤ d`. -/
private lemma degree_add_ite_eq_two_add_sub_two {d : ℕ} (hd : 1 ≤ d) :
    d + (if d = 1 then 1 else 0) = 2 + (d - 2) := by
  split_ifs <;> omega

/-- For any finite tree `T`, the pendant count satisfies the classic leaf-degree-excess identity
$p(T) = 2 + \sum_{v \in V(T)} (d_T(v) - 2)$. -/
theorem pendantCount_eq_two_add_sum_degree_sub_two [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    pendantCount T = 2 + ∑ v : V, (T.degree v - 2) := by
  classical
  obtain ⟨v₀⟩ := hT.connected.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  rcases eq_or_lt_of_le hpos with h1 | h2
  · rw [pendantCount_of_card_eq_one T h1.symm]
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hsum0 : ∑ v : V, (T.degree v - 2) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hempty : T.neighborFinset v = ∅ := by
        ext w
        simp [Subsingleton.elim w v]
      rw [← T.card_neighborFinset_eq_degree, hempty, Finset.card_empty]
      rfl
    omega
  · have hpoint :
        ∀ v : V, T.degree v + (if T.degree v = 1 then 1 else 0) = 2 + (T.degree v - 2) :=
      fun v ↦ degree_add_ite_eq_two_add_sub_two
        (one_le_degree_of_connected_of_two_le_card hT.connected h2 v)
    have hsum :
        (∑ v : V, T.degree v) + (∑ v : V, if T.degree v = 1 then 1 else 0) =
          (∑ _v : V, 2) + ∑ v : V, (T.degree v - 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ hpoint v
    have hp : (∑ v : V, if T.degree v = 1 then 1 else 0) = pendantCount T := by
      rw [pendantCount_of_two_le_card T h2, Finset.card_filter]
    have hdeg : ∑ v : V, T.degree v = 2 * T.edgeFinset.card :=
      T.sum_degrees_eq_twice_card_edges
    have hedge : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
    have hconst : (∑ _v : V, 2) = 2 * Fintype.card V := by
      simp [mul_comm]
    omega

/-- For any finite tree `T`, the number of major vertices is at most `pendantCount T - 2`. -/
theorem majorCount_le_pendantCount_sub_two_of_isTree [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    majorCount T ≤ pendantCount T - 2 := by
  classical
  cases nonempty_fintype V
  have hp := pendantCount_eq_two_add_sum_degree_sub_two hT
  have hmaj : majorCount T = ∑ v : V, if 3 ≤ T.degree v then 1 else 0 := by
    rw [majorCount_eq_card_filter, Finset.card_filter]
  have hle : (∑ v : V, if 3 ≤ T.degree v then 1 else 0) ≤ ∑ v : V, (T.degree v - 2) := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    split_ifs <;> omega
  omega

/-- For any finite tree `T` with `majorCount T = 0`, we have `pendantCount T = 2`. -/
theorem pendantCount_eq_two_of_isTree_of_majorCount_eq_zero [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hmaj : majorCount T = 0) :
    pendantCount T = 2 := by
  classical
  cases nonempty_fintype V
  rw [pendantCount_eq_two_add_sum_degree_sub_two hT]
  rw [majorCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hmaj
  have hsum0 : ∑ v : V, (T.degree v - 2) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hlt := hmaj hv
    omega
  omega

/-- For any finite tree `T`, `pendantCount T = 2` if and only if `majorCount T = 0`. -/
theorem pendantCount_eq_two_iff_majorCount_eq_zero_of_isTree [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    pendantCount T = 2 ↔ majorCount T = 0 := by
  refine ⟨fun hp ↦ ?_, pendantCount_eq_two_of_isTree_of_majorCount_eq_zero hT⟩
  have hle := majorCount_le_pendantCount_sub_two_of_isTree hT
  omega

/-- Every finite tree `T` with `majorCount T = 0` is a path graph (`p-2-0325.tex:394, 456`). -/
theorem isPathGraph_of_isTree_of_majorCount_eq_zero [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hmaj : majorCount T = 0) :
    IsPathGraph T := by
  classical
  cases nonempty_fintype V
  obtain ⟨v₀⟩ := hT.connected.nonempty
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨v₀⟩)) with h1 | h2
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
    exact (isPathGraph_def T).mpr ⟨1, le_rfl,
      ⟨⟨Fintype.equivFinOfCardEq h1.symm, fun {a b} ↦ by simp [Subsingleton.elim a b]⟩⟩⟩
  · rw [majorCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hmaj
    obtain ⟨r, hr⟩ := exists_degree_eq_one_of_isTree hT h2
    have hchild_le : ∀ u : V, (hT.childrenFinset r u).card ≤ 1 := fun u ↦ by
      by_cases hur : u = r
      · subst hur
        exact (Finset.card_le_card fun v hv ↦ (T.mem_neighborFinset u v).mpr
          ((hT.mem_childrenFinset_iff).mp hv).adj).trans
          (by rw [T.card_neighborFinset_eq_degree, hr])
      · have hp_not : hT.treeParent r u ∉ hT.childrenFinset r u := fun hc ↦ by
          have := ((hT.mem_childrenFinset_iff).mp hc).vertexLength_eq
          have := hT.vertexLength_treeParent_add_one hur; omega
        have hcard := Finset.card_le_card (s := insert (hT.treeParent r u)
          (hT.childrenFinset r u)) (t := T.neighborFinset u) fun v hv ↦
            (Finset.mem_insert.mp hv).elim
              (fun h ↦ h ▸ (T.mem_neighborFinset u _).mpr (hT.adj_treeParent hur).symm)
              (fun h ↦ (T.mem_neighborFinset u v).mpr ((hT.mem_childrenFinset_iff).mp h).adj)
        rw [Finset.card_insert_of_notMem hp_not, T.card_neighborFinset_eq_degree] at hcard
        have := hmaj (Finset.mem_univ u); omega
    have hlen_inj : Function.Injective (T.vertexLength r) := by
      suffices h : ∀ k x y, T.vertexLength r x = k → T.vertexLength r y = k → x = y from
        fun x y hxy ↦ h (T.vertexLength r x) x y rfl hxy.symm
      intro k; induction k with
      | zero => intro x y hx hy; rw [hT.vertexLength_eq_zero_iff] at hx hy; exact hx.trans hy.symm
      | succ k ih =>
        intro x y hx hy
        have hxr : x ≠ r := fun h ↦ by simp [h] at hx
        have hyr : y ≠ r := fun h ↦ by simp [h] at hy
        have := hT.vertexLength_treeParent_add_one hxr
        have := hT.vertexLength_treeParent_add_one hyr
        exact Finset.card_le_one.mp (hchild_le (hT.treeParent r x))
          x ((hT.mem_childrenFinset_iff).mpr (hT.isChild_treeParent hxr)) y (by
            rw [ih (hT.treeParent r x) (hT.treeParent r y) (by omega) (by omega)]
            exact (hT.mem_childrenFinset_iff).mpr (hT.isChild_treeParent hyr))
    let f : V → Fin (Fintype.card V) := fun v ↦ ⟨T.vertexLength r v, by
      have := hT.card_ancestorFinset r v
      have := Finset.card_le_univ (hT.ancestorFinset r v); omega⟩
    let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun x y hxy ↦ hlen_inj (congrArg Fin.val hxy), by simp⟩)
    have hstep : ∀ a b, T.vertexLength r a + 1 = T.vertexLength r b → T.Adj a b := fun a b h ↦ by
      have hb : b ≠ r := fun hbr ↦ by simp [hbr] at h
      have := hT.vertexLength_treeParent_add_one hb
      exact (hlen_inj (by omega) : hT.treeParent r b = a) ▸ hT.adj_treeParent hb
    refine (isPathGraph_def T).mpr ⟨Fintype.card V, by omega, ⟨⟨e, fun {u v} ↦ ?_⟩⟩⟩
    change (pathGraph (Fintype.card V)).Adj (f u) (f v) ↔ T.Adj u v; rw [pathGraph_adj]
    exact ⟨fun h ↦ h.elim (hstep u v) fun h ↦ (hstep v u h).symm, fun hadj ↦
      (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj |>.elim
        (fun hc ↦ Or.inl hc.vertexLength_eq.symm) (fun hc ↦ Or.inr hc.vertexLength_eq.symm)⟩

/-- For any finite tree `T` with `3 ≤ pendantCount T`, `1 ≤ majorCount T`
(`p-2-0325.tex:394, 456-457`). -/
theorem claim1_majorCount_pos [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hp : 3 ≤ pendantCount T) :
    1 ≤ majorCount T := by
  by_contra hlt
  have h0 : majorCount T = 0 := by omega
  have hp2 := pendantCount_eq_two_of_isTree_of_majorCount_eq_zero hT h0
  omega

/-- For any finite tree `T` with `3 ≤ pendantCount T`, there exists a major vertex `w : V` with
`IsMajorVertex T w` (`p-2-0325.tex:394, 456-457, 549`). -/
theorem claim1_exists_isMajorVertex [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hp : 3 ≤ pendantCount T) :
    ∃ w : V, IsMajorVertex T w := by
  classical
  cases nonempty_fintype V
  have hpos : 0 < majorCount T := claim1_majorCount_pos hT hp
  rw [majorCount_eq_card_filter, Finset.card_pos] at hpos
  obtain ⟨w, hw⟩ := hpos
  rw [Finset.mem_filter] at hw
  exact ⟨w, (isMajorVertex_iff T w).mpr hw.2⟩

private lemma isPathGraph_and_attachesAtPendant_of_forall_not_isMajorVertex
    [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (w : V)
    (C : (deleteVertex T w).ConnectedComponent) (hno : ∀ x : C, ¬ IsMajorVertex T x.1.1) :
    IsPathGraph C.toSimpleGraph ∧ AttachesAtPendant T w C := by
  classical
  cases nonempty_fintype V
  have hC_tree := isTree_connectedComponent_deleteVertex hT w C
  refine ⟨isPathGraph_of_isTree_of_majorCount_eq_zero hC_tree ?_,
    (attachesAtPendant_def T w C).mpr fun u hu_adj ↦ ?_⟩
  · rw [majorCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _; have := hno x; rw [isMajorVertex_iff] at this
    by_cases hadj : T.Adj w x.1.1
    · have := degree_eq_degree_toSimpleGraph_add_one_of_adj w C x hadj; omega
    · have := degree_eq_degree_toSimpleGraph_of_not_adj w C x hadj; omega
  · have := degree_eq_degree_toSimpleGraph_add_one_of_adj w C u hu_adj
    have := hno u; rw [isMajorVertex_iff] at this
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨u⟩)) with h1 | h2
    · exact isPendantVertex_of_card_eq_one C.toSimpleGraph h1.symm u
    · have := one_le_degree_of_connected_of_two_le_card hC_tree.connected h2 u
      exact (isPendantVertex_iff_degree_eq_one_of_two_le_card C.toSimpleGraph h2 u).mpr (by omega)

private lemma reachable_deleteVertex_of_walk_ne {T : SimpleGraph V} {w a b : V}
    (ha : a ≠ w) (hb : b ≠ w) (q : T.Walk a b) (hq : ∀ z ∈ q.support, z ≠ w) :
    (deleteVertex T w).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  rw [deleteVertex_def]; exact ⟨q.induce {v : V | v ≠ w} hq⟩

/-- Every finite tree `T` with at least one major vertex admits a peripheral major vertex `w` and
a distinguished component `C₁` of `deleteVertex T w` such that every other component `C ≠ C₁`
contains no major vertices of `T`, is a path graph, and attaches to `w` at a pendant vertex
(`p-2-0325.tex:549-553`). -/
theorem exists_peripheral_isMajorVertex [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hmaj : 1 ≤ majorCount T) :
    ∃ (w : V) (C₁ : (deleteVertex T w).ConnectedComponent),
      IsMajorVertex T w ∧
        ∀ C : (deleteVertex T w).ConnectedComponent, C ≠ C₁ →
          (∀ x : C, ¬ IsMajorVertex T x.1.1) ∧
          IsPathGraph C.toSimpleGraph ∧
          AttachesAtPendant T w C := by
  classical
  cases nonempty_fintype V
  obtain ⟨r⟩ := hT.connected.nonempty
  obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image
    (Finset.univ.filter fun v : V ↦ 3 ≤ T.degree v) (T.vertexLength r)
    (Finset.card_pos.mp (by rw [← majorCount_eq_card_filter]; exact hmaj))
  have hw : IsMajorVertex T w := (isMajorVertex_iff T w).mpr (Finset.mem_filter.mp hw_mem).2
  have hnot_lt : ∀ v, T.vertexLength r w < T.vertexLength r v → ¬ IsMajorVertex T v :=
    fun v hlt hv ↦ absurd (hw_max v
      (Finset.mem_filter.mpr ⟨Finset.mem_univ v, (isMajorVertex_iff T v).mp hv⟩)) (by omega)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : (deleteVertex T w).ConnectedComponent,
      ∀ C ≠ C₁, ∀ x : C, ¬ IsMajorVertex T x.1.1 := by
    by_cases hwr : w = r
    · obtain ⟨C₁⟩ := Fintype.card_pos_iff.mp (by
        rw [card_connectedComponent_deleteVertex_eq_degree hT w]
        have := (isMajorVertex_iff T w).mp hw; omega)
      exact ⟨C₁, fun C _ x ↦ hnot_lt x.1.1 (by
        have h0 : T.vertexLength r w = 0 := hwr ▸ vertexLength_self T r
        have := hT.vertexLength_pos_of_ne (fun h ↦ x.1.2 (h.trans hwr.symm)); omega)⟩
    · refine ⟨(deleteVertex T w).connectedComponentMk ⟨r, Ne.symm hwr⟩,
        fun C hne x ↦ hnot_lt x.1.1 ?_⟩
      apply hT.vertexLength_lt_of_isAncestor_ne _ x.1.2.symm
      by_contra hnot; rw [hT.isAncestor_def] at hnot
      exact hne (((C.mem_supp_iff x.1).mp x.2).symm.trans (ConnectedComponent.eq.mpr
        (reachable_deleteVertex_of_walk_ne (Ne.symm hwr) x.1.2 (hT.uniquePath r x.1.1)
          fun z hz hzw ↦ hnot (hzw ▸ hz))).symm)
  exact ⟨w, C₁, hw, fun C hne ↦ ⟨hC₁ C hne,
    isPathGraph_and_attachesAtPendant_of_forall_not_isMajorVertex hT w C (hC₁ C hne)⟩⟩

/-- **Claim 1** (`p-2-0325.tex:543-546`): for any finite graph `T` and real number `lam` such that
`T.eigenvalueMultiplicity lam = pendantCount T - 2` and `4 ≤ pendantCount T`, deleting any vertex
`v : V` leaves `1 ≤ (deleteVertex T v).eigenvalueMultiplicity lam`. -/
theorem claim1_deleteVertex_eigenvalueMultiplicity_pos [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {lam : ℝ}
    (hm : T.eigenvalueMultiplicity lam = pendantCount T - 2)
    (hp : 4 ≤ pendantCount T) (v : V) :
    1 ≤ (deleteVertex T v).eigenvalueMultiplicity lam := by
  have hinter := eigenvalueMultiplicity_le_deleteVertex_add_one T lam v
  omega

/-- **Claim 1** (`p-2-0325.tex:543-546`, eigenvalue form): for any finite graph `T` and real number
`lam` with `T.eigenvalueMultiplicity lam = pendantCount T - 2` and `4 ≤ pendantCount T`, `lam` is an
eigenvalue of `deleteVertex T v` for every vertex `v : V`. -/
theorem claim1_isEigenvalue_deleteVertex [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {lam : ℝ}
    (hm : T.eigenvalueMultiplicity lam = pendantCount T - 2)
    (hp : 4 ≤ pendantCount T) (v : V) :
    IsEigenvalue (deleteVertex T v) lam := by
  rw [isEigenvalue_iff_pos_eigenvalueMultiplicity]
  exact claim1_deleteVertex_eigenvalueMultiplicity_pos hm hp v

end Claim1

/-! ### 4. Claim 2 (`p-2-0325.tex:555-569`) and Repaired Claim 3 (`p-2-0325.tex:571-583`) -/

section Claim2AndClaim3

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- For a finite tree `T`, vertex `w : V`, and `lam : ℝ`, the sum of component multiplicity
deficits `(pendantCount C.toSimpleGraph - 1) - C.toSimpleGraph.eigenvalueMultiplicity lam` plus
`(deleteVertex T w).eigenvalueMultiplicity lam` equals
`∑ C, (pendantCount C.toSimpleGraph - 1)`. -/
theorem sum_component_deficit_add_deleteVertex_eigenvalueMultiplicity
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (w : V) (lam : ℝ) :
    (∑ C : (deleteVertex T w).ConnectedComponent,
        ((pendantCount C.toSimpleGraph - 1) - C.toSimpleGraph.eigenvalueMultiplicity lam)) +
      (deleteVertex T w).eigenvalueMultiplicity lam =
    ∑ C : (deleteVertex T w).ConnectedComponent, (pendantCount C.toSimpleGraph - 1) := by
  rw [eigenvalueMultiplicity_eq_sum_connectedComponent (deleteVertex T w) lam,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have hle : C.toSimpleGraph.eigenvalueMultiplicity lam ≤ pendantCount C.toSimpleGraph - 1 :=
    tree_eigenvalueMultiplicity_le_pendantCount_sub_one
      (isTree_connectedComponent_deleteVertex hT w C) lam
  omega

/-- Under the Parter-vertex multiplicity condition
`T.eigenvalueMultiplicity lam + 1 ≤ (deleteVertex T w).eigenvalueMultiplicity lam` and the leaf-sum
bound `∑ C, (pendantCount C.toSimpleGraph - 1) ≤ pendantCount T`, the total component multiplicity
deficit across all components of `deleteVertex T w` is at most `1`. -/
theorem sum_component_deficit_le_one_of_deleteVertex_multiplicity_ge
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {lam : ℝ} {w : V}
    (hm : T.eigenvalueMultiplicity lam = pendantCount T - 2)
    (hp : ∑ C : (deleteVertex T w).ConnectedComponent,
      (pendantCount C.toSimpleGraph - 1) ≤ pendantCount T)
    (hinter : T.eigenvalueMultiplicity lam + 1 ≤ (deleteVertex T w).eigenvalueMultiplicity lam) :
    (∑ C : (deleteVertex T w).ConnectedComponent,
      ((pendantCount C.toSimpleGraph - 1) - C.toSimpleGraph.eigenvalueMultiplicity lam)) ≤ 1 := by
  have hp2 : 2 ≤ pendantCount T := two_le_pendantCount_of_isTree hT
  have hsum := sum_component_deficit_add_deleteVertex_eigenvalueMultiplicity hT w lam
  omega

/-- **Claim 2** (`p-2-0325.tex:555-569`, general inequality form):
Let `T` be a finite tree with `T.eigenvalueMultiplicity lam = pendantCount T - 2`, and let `w : V`
be a vertex such that `∑ C, (pendantCount C.toSimpleGraph - 1) ≤ pendantCount T` and
`T.eigenvalueMultiplicity lam + 1 ≤ (deleteVertex T w).eigenvalueMultiplicity lam`. Then every
connected component `C` of `deleteVertex T w` satisfies
`pendantCount C.toSimpleGraph - 2 ≤ C.toSimpleGraph.eigenvalueMultiplicity lam` and
`C.toSimpleGraph.eigenvalueMultiplicity lam ≤ pendantCount C.toSimpleGraph - 1`. -/
theorem claim2_of_deleteVertex_multiplicity_ge
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {lam : ℝ} {w : V}
    (hm : T.eigenvalueMultiplicity lam = pendantCount T - 2)
    (hp : ∑ C : (deleteVertex T w).ConnectedComponent,
      (pendantCount C.toSimpleGraph - 1) ≤ pendantCount T)
    (hinter : T.eigenvalueMultiplicity lam + 1 ≤ (deleteVertex T w).eigenvalueMultiplicity lam)
    (C : (deleteVertex T w).ConnectedComponent) :
    pendantCount C.toSimpleGraph - 2 ≤ C.toSimpleGraph.eigenvalueMultiplicity lam ∧
      C.toSimpleGraph.eigenvalueMultiplicity lam ≤ pendantCount C.toSimpleGraph - 1 := by
  have hC_tree : C.toSimpleGraph.IsTree := isTree_connectedComponent_deleteVertex hT w C
  have hupper : C.toSimpleGraph.eigenvalueMultiplicity lam ≤ pendantCount C.toSimpleGraph - 1 :=
    tree_eigenvalueMultiplicity_le_pendantCount_sub_one hC_tree lam
  have hdef_sum := sum_component_deficit_le_one_of_deleteVertex_multiplicity_ge hT hm hp hinter
  have hdef_C :
      (pendantCount C.toSimpleGraph - 1) - C.toSimpleGraph.eigenvalueMultiplicity lam ≤
        ∑ C' : (deleteVertex T w).ConnectedComponent,
          ((pendantCount C'.toSimpleGraph - 1) - C'.toSimpleGraph.eigenvalueMultiplicity lam) :=
    Finset.single_le_sum
      (f := fun C' : (deleteVertex T w).ConnectedComponent ↦
        (pendantCount C'.toSimpleGraph - 1) - C'.toSimpleGraph.eigenvalueMultiplicity lam)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ C)
  exact ⟨by omega, hupper⟩

/-- **Claim 2** (`p-2-0325.tex:555-569`, equality leaf-sum form):
When `pendantCount T = ∑ C, (pendantCount C.toSimpleGraph - 1)` and
`(deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1`, every component
`C` of `deleteVertex T w` satisfies
`pendantCount C.toSimpleGraph - 2 ≤ C.toSimpleGraph.eigenvalueMultiplicity lam ≤
pendantCount C.toSimpleGraph - 1`. -/
theorem claim2_component_eigenvalueMultiplicity_bounds
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {lam : ℝ} {w : V}
    (hm : T.eigenvalueMultiplicity lam = pendantCount T - 2)
    (hp : pendantCount T = ∑ C : (deleteVertex T w).ConnectedComponent,
      (pendantCount C.toSimpleGraph - 1))
    (hinter : (deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1)
    (C : (deleteVertex T w).ConnectedComponent) :
    pendantCount C.toSimpleGraph - 2 ≤ C.toSimpleGraph.eigenvalueMultiplicity lam ∧
      C.toSimpleGraph.eigenvalueMultiplicity lam ≤ pendantCount C.toSimpleGraph - 1 :=
  claim2_of_deleteVertex_multiplicity_ge hT hm hp.symm.le hinter.symm.le C

private lemma eigenvalueMultiplicity_deleteVertex_pendant_eq_zero_of_inGammaZero
    {W : Type u} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
    {lam : ℝ} (hΓ0 : InGammaZero lam G) {u : W} (hu : IsPendantVertex G u) :
    (deleteVertex G u).eigenvalueMultiplicity lam = 0 := by
  rcases (inGammaZero_def lam G).mp hΓ0 with ⟨i, m, n, hcos, hn1, hmod, ⟨e⟩⟩
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp
      (by simpa using (Fintype.card_congr e.toEquiv).le)
    have : IsEmpty {x : W // x ≠ u} := ⟨fun x ↦ x.2 (Subsingleton.elim x.1 u)⟩
    exact (SimpleGraph.finrank_eigenspace_eq_eigenvalueMultiplicity _ lam).symm.trans
      Module.finrank_zero_of_subsingleton
  · have heu := (Iso.isPendantVertex_iff e u).mp hu
    obtain ⟨e'⟩ := deleteVertex_pathGraph_pendant_iso hn2 heu
    let e_del : deleteVertex G u ≃g deleteVertex (pathGraph n) (e u) := e.deleteVertex u
    exact eigenvalueMultiplicity_eq_zero_of_inGammaTwoZero ((inGammaTwoZero_def lam _).mpr
      ⟨(SimpleGraph.Iso.isTree_iff (e_del.trans e')).mpr (isTree_pathGraph.mpr (by omega)),
        n, e u, (inGammaZero_def lam _).mpr ⟨i, m, n, hcos, hn1, hmod, ⟨Iso.refl⟩⟩,
        heu, ⟨e_del⟩⟩)

omit [Fintype V] [DecidableEq V] in
private lemma attachesAtPendant_of_not_attachesAtNonPendant {T : SimpleGraph V} {w : V}
    {C : (deleteVertex T w).ConnectedComponent} (h : ¬ AttachesAtNonPendant T w C) :
    AttachesAtPendant T w C := by
  rw [attachesAtPendant_def]
  intro u hu
  by_contra hnp
  exact h ((attachesAtNonPendant_def T w C).mpr ⟨u, hu, hnp⟩)

private lemma card_filter_degree_eq_one_eq_pendantCount_sub_one_add_ite
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (w : V)
    (C : (deleteVertex T w).ConnectedComponent) [Decidable (AttachesAtNonPendant T w C)] :
    (Finset.univ.filter fun x : C ↦ T.degree x.1.1 = 1).card =
      (pendantCount C.toSimpleGraph - 1) + if AttachesAtNonPendant T w C then 1 else 0 := by
  by_cases hnon : AttachesAtNonPendant T w C
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hnon).elim,
      card_filter_degree_eq_one_of_attachesAtNonPendant hT w C hnon]
    have hp := two_le_pendantCount_of_isTree (isTree_connectedComponent_deleteVertex hT w C)
    omega
  · have hpend := attachesAtPendant_of_not_attachesAtNonPendant hnon
    rw [ite_eq_right_iff.mpr fun h ↦ (hnon h).elim, add_zero,
      card_filter_degree_eq_one_of_attachesAtPendant hT w C hpend]

/-- **Claim 2** (`p-2-0325.tex:549-555`, unconditional form):
Let `T` be a finite tree with `T.eigenvalueMultiplicity lam = pendantCount T - 2`, and let `w : V`
be a major vertex such that every connected component `C ≠ C₁` of `deleteVertex T w` is a path
graph. Then every component `C` of `deleteVertex T w` satisfies
`pendantCount C.toSimpleGraph - 2 ≤ C.toSimpleGraph.eigenvalueMultiplicity lam ≤
pendantCount C.toSimpleGraph - 1`. -/
theorem claim2 {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {lam : ℝ} {w : V}
    (hm : T.eigenvalueMultiplicity lam = pendantCount T - 2)
    (hw : IsMajorVertex T w)
    (C₁ : (deleteVertex T w).ConnectedComponent)
    (hrest : ∀ C : (deleteVertex T w).ConnectedComponent,
      C ≠ C₁ → IsPathGraph C.toSimpleGraph)
    (C : (deleteVertex T w).ConnectedComponent) :
    pendantCount C.toSimpleGraph - 2 ≤ C.toSimpleGraph.eigenvalueMultiplicity lam ∧
      C.toSimpleGraph.eigenvalueMultiplicity lam ≤ pendantCount C.toSimpleGraph - 1 := by
  classical
  have hw_deg : 3 ≤ T.degree w := (isMajorVertex_iff T w).mp hw
  have hC_tree := isTree_connectedComponent_deleteVertex hT w C
  refine ⟨?_, tree_eigenvalueMultiplicity_le_pendantCount_sub_one hC_tree lam⟩
  let defC : (deleteVertex T w).ConnectedComponent → ℕ := fun D ↦
    (pendantCount D.toSimpleGraph - 1) - D.toSimpleGraph.eigenvalueMultiplicity lam
  let npC : (deleteVertex T w).ConnectedComponent → ℕ := fun D ↦
    if AttachesAtNonPendant T w D then 1 else 0
  have hp_decomp :
      pendantCount T =
        (∑ D : (deleteVertex T w).ConnectedComponent, (defC D + npC D)) +
          (deleteVertex T w).eigenvalueMultiplicity lam := by
    have hp_sum :=
      pendantCount_eq_sum_card_filter_degree_eq_one (T := T) (by omega : 2 ≤ T.degree w)
    have hcard_sum :
        (∑ D : (deleteVertex T w).ConnectedComponent,
            (Finset.univ.filter fun x : D ↦ T.degree x.1.1 = 1).card) =
          (∑ D : (deleteVertex T w).ConnectedComponent, (pendantCount D.toSimpleGraph - 1)) +
            ∑ D : (deleteVertex T w).ConnectedComponent, npC D := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      exact card_filter_degree_eq_one_eq_pendantCount_sub_one_add_ite hT w D
    have hdef_sum := sum_component_deficit_add_deleteVertex_eigenvalueMultiplicity hT w lam
    have hadd :
        (∑ D : (deleteVertex T w).ConnectedComponent, (defC D + npC D)) =
          (∑ D : (deleteVertex T w).ConnectedComponent, defC D) +
            ∑ D : (deleteVertex T w).ConnectedComponent, npC D :=
      Finset.sum_add_distrib
    have hdef_eq :
        (∑ D : (deleteVertex T w).ConnectedComponent, defC D) =
          ∑ D : (deleteVertex T w).ConnectedComponent,
            ((pendantCount D.toSimpleGraph - 1) - D.toSimpleGraph.eigenvalueMultiplicity lam) :=
      rfl
    rw [hp_sum, hcard_sum, ← hdef_sum, hadd, hdef_eq]
    omega
  by_cases hex : ∃ C₂ ≠ C₁, AttachesAtPendant T w C₂ ∧ IsEigenvalue C₂.toSimpleGraph lam
  · obtain ⟨C₂, hne, hpend₂, heig⟩ := hex
    have hΓ0 := (inGammaZero_iff_isPathGraph_and_isEigenvalue C₂.toSimpleGraph lam).mpr
      ⟨hrest C₂ hne, heig⟩
    obtain ⟨u₂, hu₂_adj, _⟩ := existsUnique_neighbor_in_component_of_isTree hT w C₂
    have hinter :
        (deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1 :=
      (lemma2_2_eigenvalueMultiplicity_deleteVertex_eq_add_one_iff hT w lam).mpr
        ⟨C₂, u₂, hu₂_adj, by
          rw [eigenvalueMultiplicity_deleteVertex_pendant_eq_zero_of_inGammaZero hΓ0
              ((attachesAtPendant_def T w C₂).mp hpend₂ u₂ hu₂_adj),
            eigenvalueMultiplicity_eq_one_of_inGammaZero hΓ0]⟩
    have hp2 : 2 ≤ pendantCount T := two_le_pendantCount_of_isTree hT
    have hpC : 2 ≤ pendantCount C.toSimpleGraph := two_le_pendantCount_of_isTree hC_tree
    have hsum_one : ∑ D : (deleteVertex T w).ConnectedComponent, (defC D + npC D) = 1 := by omega
    have hC_le : defC C ≤ 1 := by
      rw [← hsum_one]
      exact (Nat.le_add_right (defC C) (npC C)).trans
        (Finset.single_le_sum (f := fun D ↦ defC D + npC D)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ C))
    dsimp [defC] at hC_le
    omega
  · push Not at hex
    by_cases hC : C = C₁
    · subst hC
      have hp2 : 2 ≤ pendantCount T := two_le_pendantCount_of_isTree hT
      have hpC : 2 ≤ pendantCount C.toSimpleGraph := two_le_pendantCount_of_isTree hC_tree
      have hinter := eigenvalueMultiplicity_le_deleteVertex_add_one T lam w
      have hsum_le : ∑ D : (deleteVertex T w).ConnectedComponent, (defC D + npC D) ≤ 3 := by
        omega
      have hterm : ∀ D ∈ Finset.univ.erase C, 1 ≤ defC D + npC D := by
        intro D hD
        have hne : D ≠ C := (Finset.mem_erase.mp hD).1
        by_cases hnon : AttachesAtNonPendant T w D
        · have hnp : npC D = 1 := ite_eq_left_iff.mpr fun h ↦ (h hnon).elim
          omega
        · have hpend := attachesAtPendant_of_not_attachesAtNonPendant hnon
          have hnot_eig : ¬ IsEigenvalue D.toSimpleGraph lam := hex D hne hpend
          rw [isEigenvalue_iff_pos_eigenvalueMultiplicity] at hnot_eig
          have hm0 : D.toSimpleGraph.eigenvalueMultiplicity lam = 0 := by omega
          have hpD : pendantCount D.toSimpleGraph = 2 := (hrest D hne).pendantCount_eq_two
          have hdef1 : defC D = 1 := by
            dsimp [defC]
            rw [hpD, hm0]
          omega
      have hcard_erase : 2 ≤ (Finset.univ.erase C).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ C), Finset.card_univ,
          card_connectedComponent_deleteVertex_eq_degree hT w]
        omega
      have herase_ge : 2 ≤ ∑ D ∈ Finset.univ.erase C, (defC D + npC D) := by
        calc 2 ≤ (Finset.univ.erase C).card := hcard_erase
          _ = ∑ _D ∈ Finset.univ.erase C, 1 := by simp
          _ ≤ ∑ D ∈ Finset.univ.erase C, (defC D + npC D) := Finset.sum_le_sum hterm
      rw [← Finset.add_sum_erase Finset.univ (fun D ↦ defC D + npC D) (Finset.mem_univ C)]
        at hsum_le
      have hdefC : defC C ≤ 1 := by omega
      dsimp [defC] at hdefC
      omega
    · rw [(hrest C hC).pendantCount_eq_two]; exact Nat.zero_le _

/-- **Repaired Claim 3** (`p-2-0325.tex:571-583`, Parter-vertex form):
Let `T` be a finite tree with `T.eigenvalueMultiplicity lam = pendantCount T - 2`, and let `w : V`
be a Parter vertex (`(deleteVertex T w).eigenvalueMultiplicity lam =
T.eigenvalueMultiplicity lam + 1`) satisfying
`∑ C, (pendantCount C.toSimpleGraph - 1) ≤ pendantCount T`. If a connected component `C₁` of
`deleteVertex T w` satisfies
`C₁.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C₁.toSimpleGraph - 2`, then every other
connected component `C ≠ C₁` satisfies
`C.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C.toSimpleGraph - 1`. -/
theorem claim3_repaired_of_parter_vertex
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {lam : ℝ} {w : V}
    (hm : T.eigenvalueMultiplicity lam = pendantCount T - 2)
    (hp : ∑ C : (deleteVertex T w).ConnectedComponent,
      (pendantCount C.toSimpleGraph - 1) ≤ pendantCount T)
    (hinter : (deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1)
    {C₁ C : (deleteVertex T w).ConnectedComponent}
    (hC₁ : C₁.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C₁.toSimpleGraph - 2)
    (hne : C ≠ C₁) :
    C.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C.toSimpleGraph - 1 := by
  classical
  have hC₁_tree : C₁.toSimpleGraph.IsTree := isTree_connectedComponent_deleteVertex hT w C₁
  have hpC₁ : 2 ≤ pendantCount C₁.toSimpleGraph := two_le_pendantCount_of_isTree hC₁_tree
  have hC_tree : C.toSimpleGraph.IsTree := isTree_connectedComponent_deleteVertex hT w C
  have hupper : C.toSimpleGraph.eigenvalueMultiplicity lam ≤ pendantCount C.toSimpleGraph - 1 :=
    tree_eigenvalueMultiplicity_le_pendantCount_sub_one hC_tree lam
  have hdef_sum :=
    sum_component_deficit_le_one_of_deleteVertex_multiplicity_ge hT hm hp hinter.symm.le
  let f : (deleteVertex T w).ConnectedComponent → ℕ := fun D ↦
    (pendantCount D.toSimpleGraph - 1) - D.toSimpleGraph.eigenvalueMultiplicity lam
  have hpair_le : f C + f C₁ ≤ ∑ D : (deleteVertex T w).ConnectedComponent, f D := by
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hsum_le : f C + f C₁ ≤ 1 := hpair_le.trans hdef_sum
  have hfC₁ : f C₁ = 1 := by
    dsimp [f]
    omega
  have hfC : f C = 0 := by
    omega
  dsimp [f] at hfC
  omega

/-- **Repaired Claim 3** (`p-2-0325.tex:571-583`, equality leaf-sum form):
When `pendantCount T = ∑ C, (pendantCount C.toSimpleGraph - 1)` and
`(deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1`, if a component
`C₁` of `deleteVertex T w` satisfies
`C₁.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C₁.toSimpleGraph - 2`, then every other
component `C ≠ C₁` satisfies
`C.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C.toSimpleGraph - 1`. -/
theorem claim3_repaired_of_parter_vertex_of_eq
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {lam : ℝ} {w : V}
    (hm : T.eigenvalueMultiplicity lam = pendantCount T - 2)
    (hp : pendantCount T = ∑ C : (deleteVertex T w).ConnectedComponent,
      (pendantCount C.toSimpleGraph - 1))
    (hinter : (deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1)
    {C₁ C : (deleteVertex T w).ConnectedComponent}
    (hC₁ : C₁.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C₁.toSimpleGraph - 2)
    (hne : C ≠ C₁) :
    C.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C.toSimpleGraph - 1 :=
  claim3_repaired_of_parter_vertex hT hm hp.symm.le hinter hC₁ hne

/-- **Section 3 Case 1 multiplicity forcing** (`p-2-0325.tex:596-607`):
When `(∑ C, (pendantCount C.toSimpleGraph - 1)) + 1 ≤ pendantCount T` (as occurs when at least one
component of `deleteVertex T w` attaches at a non-pendant vertex) and
`T.eigenvalueMultiplicity lam + 1 ≤ (deleteVertex T w).eigenvalueMultiplicity lam`, every connected
component `C` of `deleteVertex T w` attains the Theorem 1.1 upper bound
`C.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C.toSimpleGraph - 1`. -/
theorem forall_component_eigenvalueMultiplicity_eq_pendantCount_sub_one_of_nonPendant
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {lam : ℝ} {w : V}
    (hm : T.eigenvalueMultiplicity lam = pendantCount T - 2)
    (hp : (∑ C : (deleteVertex T w).ConnectedComponent,
      (pendantCount C.toSimpleGraph - 1)) + 1 ≤ pendantCount T)
    (hinter : T.eigenvalueMultiplicity lam + 1 ≤ (deleteVertex T w).eigenvalueMultiplicity lam)
    (C : (deleteVertex T w).ConnectedComponent) :
    C.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C.toSimpleGraph - 1 := by
  have hp2 : 2 ≤ pendantCount T := two_le_pendantCount_of_isTree hT
  have hC_tree : C.toSimpleGraph.IsTree := isTree_connectedComponent_deleteVertex hT w C
  have hupper : C.toSimpleGraph.eigenvalueMultiplicity lam ≤ pendantCount C.toSimpleGraph - 1 :=
    tree_eigenvalueMultiplicity_le_pendantCount_sub_one hC_tree lam
  have hsum := sum_component_deficit_add_deleteVertex_eigenvalueMultiplicity hT w lam
  have hdef_zero :
      (∑ C' : (deleteVertex T w).ConnectedComponent,
        ((pendantCount C'.toSimpleGraph - 1) -
          C'.toSimpleGraph.eigenvalueMultiplicity lam)) = 0 := by
    omega
  have hdef_C :
      (pendantCount C.toSimpleGraph - 1) - C.toSimpleGraph.eigenvalueMultiplicity lam ≤
        ∑ C' : (deleteVertex T w).ConnectedComponent,
          ((pendantCount C'.toSimpleGraph - 1) - C'.toSimpleGraph.eigenvalueMultiplicity lam) :=
    Finset.single_le_sum
      (f := fun C' : (deleteVertex T w).ConnectedComponent ↦
        (pendantCount C'.toSimpleGraph - 1) - C'.toSimpleGraph.eigenvalueMultiplicity lam)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ C)
  omega

end Claim2AndClaim3

end Papers.arxiv_2403_17715
