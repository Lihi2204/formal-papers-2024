module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Zhipeng Gao, Xiangzhou Liu,
   and Jun Yue, "A short note on spanning even trees", arXiv:2408.07056 (v1),
   https://arxiv.org/abs/2408.07056v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2408_07056.TreeGluing
import Papers.arxiv_2408_07056.ComponentSurgery

/-!
# Boundary-Edge Properties and Additive Component-Chain Surgeries

This module proves under standard Lean axioms the boundary-edge exclusions and additive-chain
tree-gluing surgeries for vertex-maximal non-spanning good even trees in `arXiv:2408.07056v1`:

1. **Boundary-edge claim for vertex-maximal good even trees**
   (`not_adj_left_and_exists_adj_right_of_maximal_isGoodEvenTree`,
   `not_adj_right_oddComponent_of_maximal_isGoodEvenTree`): if `T` is a vertex-maximal
   non-spanning good even tree with leaf-containing bipartition `(X₀, Y₀)`, then no edge joins
   `X₀` to `T.vertsᶜ`, at least one edge joins `Y₀` to `T.vertsᶜ`, and no edge from `Y₀` enters a
   nonbipartite component of the complement `{1, 2}`-factor.
2. **Additive bipartite `{1, 2}`-component chain surgeries** (`EvenComp`, `IsComplementCompBip`,
   `AddChain`, `AddReach`, `contradict_max_via_erased_addChain_chord`,
   `contradict_max_via_open_addChain_oddCycle`, `contradict_max_via_two_arm_addChains`): gluing
   erased-tip, open-tip, and branched additive chains onto `T` constructs a strictly larger good
   even tree whenever an additive chain closes back into `Y₀`, enters an odd-cycle component, or
   meets a chord inside the union of right parts.

## Main declarations

- `Papers.arxiv_2408_07056.not_adj_left_and_exists_adj_right_of_maximal_isGoodEvenTree`
- `Papers.arxiv_2408_07056.not_adj_right_oddComponent_of_maximal_isGoodEvenTree`
- `Papers.arxiv_2408_07056.EvenComp`, `Papers.arxiv_2408_07056.IsComplementCompBip`,
  `Papers.arxiv_2408_07056.AddChain`, `Papers.arxiv_2408_07056.AddReach`
- `Papers.arxiv_2408_07056.contradict_max_via_erased_addChain_chord`
- `Papers.arxiv_2408_07056.contradict_max_via_open_addChain_oddCycle`
- `Papers.arxiv_2408_07056.contradict_max_via_two_arm_addChains`

## Source correspondence

Corresponds to Claim 1 (`\label{X_{0}}`, `main.tex` lines 258–265) and the additive-chain tree
constructions inside  (`main.tex` lines 267–310) in Section 2 of
`arXiv:2408.07056v1` (`main.tex`).
-/

public section

open SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2408_07056

section ComplementComponentHelpers

variable {V : Type*}

private abbrev compSet {U : Set V} {F : SimpleGraph U} (C : F.ConnectedComponent) : Set V :=
  Subtype.val '' C.supp

private def compEquiv {U : Set V} {F : SimpleGraph U} (C : F.ConnectedComponent) :
    C.supp ≃ compSet C where
  toFun x := ⟨x.1.1, x.1, x.2, rfl⟩
  invFun y :=
    ⟨⟨y.1, by obtain ⟨u, _, heq⟩ := y.2; exact heq ▸ u.2⟩,
      by
        obtain ⟨u, hu, heq⟩ := y.2
        have huy : u = ⟨y.1, heq ▸ u.2⟩ := Subtype.ext heq
        exact huy ▸ hu⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def compIso {U : Set V} {F : SimpleGraph U} (C : F.ConnectedComponent) :
    F.induce C.supp ≃g (F.induce C.supp).map (compEquiv C).toEmbedding where
  toEquiv := compEquiv C
  map_rel_iff' := by
    intro a b; rw [map_adj]
    exact ⟨fun ⟨u, v, huv, hua, hvb⟩ ↦
        (compEquiv C).injective hua ▸ (compEquiv C).injective hvb ▸ huv,
      fun hab ↦ ⟨a, b, hab, rfl, rfl⟩⟩

private abbrev compGraph {U : Set V} {F : SimpleGraph U} (C : F.ConnectedComponent) :
    SimpleGraph (compSet C) :=
  (F.induce C.supp).map (compEquiv C).toEmbedding

private lemma compSet_disjoint {T_verts : Set V} {F : SimpleGraph ↑T_vertsᶜ}
    (C : F.ConnectedComponent) : Disjoint T_verts (Subtype.val '' C.supp) :=
  Set.disjoint_left.mpr fun _ hvT ⟨u, _, hu⟩ ↦ u.2 (hu ▸ hvT)

/-- Distinct connected components of `F : SimpleGraph U` have disjoint ambient vertex images in
`V`. -/
theorem compSet_pairwise_disjoint {U : Set V} {F : SimpleGraph U}
    {C₁ C₂ : F.ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (Subtype.val '' C₁.supp) (Subtype.val '' C₂.supp) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
  obtain rfl : u₁ = u₂ := Subtype.ext heq.symm
  exact hne (hu₁.symm.trans hu₂)

private lemma compGraph_le_induce {G : SimpleGraph V} {U : Set V} {F : SimpleGraph U}
    (hFU : F ≤ G.induce U) (C : F.ConnectedComponent) :
    compGraph C ≤ G.induce (compSet C) := by
  intro x y hxy
  obtain ⟨a, b, hab, rfl, rfl⟩ := ((F.induce C.supp).map_adj _ x y).mp hxy
  exact hFU hab

private lemma compGraph_connected [Finite V] {U : Set V} {H F : SimpleGraph U}
    (hF : H.IsComponentRegularFactor F 1 2) (C : F.ConnectedComponent) :
    (compGraph C).Connected := by
  have hc : (F.induce C.supp).Connected := by
    rcases connectedComponent_dichotomy hF C with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> exact h
  exact (compIso C).connected_iff.mp hc

private lemma ncard_neighborSet_compGraph {U : Set V} {F : SimpleGraph U}
    (C : F.ConnectedComponent) (x : C.supp) :
    ((compGraph C).neighborSet (compEquiv C x)).ncard =
      ((F.induce C.supp).neighborSet x).ncard := by
  change (((F.induce C.supp).map (compEquiv C).toEmbedding).neighborSet
      ((compEquiv C).toEmbedding x)).ncard =
    ((F.induce C.supp).neighborSet x).ncard
  rw [(F.induce C.supp).neighborSet_map (compEquiv C).toEmbedding x,
    Set.ncard_image_of_injective _ (compEquiv C).toEmbedding.injective]

private lemma compGraph_deg_dichotomy [Finite V] {U : Set V} {H F : SimpleGraph U}
    (hF : H.IsComponentRegularFactor F 1 2) (C : F.ConnectedComponent) :
    (∀ y : compSet C, ((compGraph C).neighborSet y).ncard = 1) ∨
      (∀ y : compSet C, ((compGraph C).neighborSet y).ncard = 2) := by
  rcases connectedComponent_dichotomy hF C with ⟨h1, _⟩ | ⟨h2, _⟩
  · refine .inl fun y ↦ ?_
    obtain ⟨x, rfl⟩ := (compEquiv C).surjective y
    rw [ncard_neighborSet_compGraph, ncard_neighborSet_induce_connectedComponent_supp C x.2]
    exact h1 x.1 x.2
  · refine .inr fun y ↦ ?_
    obtain ⟨x, rfl⟩ := (compEquiv C).surjective y
    rw [ncard_neighborSet_compGraph, ncard_neighborSet_induce_connectedComponent_supp C x.2]
    exact h2 x.1 x.2

private lemma compGraph_deg_two_of_not_isBipartite [Finite V] {U : Set V} {H F : SimpleGraph U}
    (hF : H.IsComponentRegularFactor F 1 2) (C : F.ConnectedComponent)
    (hnbip : ¬ (F.induce C.supp).IsBipartite) :
    ¬ (compGraph C).IsBipartite ∧ ∀ y : compSet C, ((compGraph C).neighborSet y).ncard = 2 := by
  have hnbip' : ¬ (compGraph C).IsBipartite := fun ⟨c⟩ ↦ hnbip ⟨c.comp (compIso C).toHom⟩
  rcases connectedComponent_dichotomy hF C with ⟨_, _, _, hbip, _⟩ | ⟨h2, _⟩
  · exact (hnbip hbip).elim
  · refine ⟨hnbip', fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (compEquiv C).surjective y
    rw [ncard_neighborSet_compGraph, ncard_neighborSet_induce_connectedComponent_supp C x.2]
    exact h2 x.1 x.2

/-- Balanced ambient bipartition `(XY.1, XY.2)` in `V` of a connected component `C` of a factor
`F : SimpleGraph U`. -/
def IsComplementCompBip {U : Set V} (F : SimpleGraph U) (C : F.ConnectedComponent)
    (XY : Set V × Set V) : Prop :=
  XY.1 ∪ XY.2 = compSet C ∧
    Disjoint XY.1 XY.2 ∧
    (∀ ⦃a b : compSet C⦄, (compGraph C).Adj a b →
      (a.1 ∈ XY.1 ∧ b.1 ∈ XY.2) ∨ (a.1 ∈ XY.2 ∧ b.1 ∈ XY.1)) ∧
    XY.1.ncard = XY.2.ncard

/-- Vertex-cover equality `XY.1 ∪ XY.2 = Subtype.val '' C.supp` for `IsComplementCompBip`. -/
theorem IsComplementCompBip.union_eq {U : Set V} {F : SimpleGraph U} {C : F.ConnectedComponent}
    {XY : Set V × Set V} (h : IsComplementCompBip F C XY) :
    XY.1 ∪ XY.2 = Subtype.val '' C.supp := h.1

/-- Disjointness of `XY.1` and `XY.2` for `IsComplementCompBip`. -/
theorem IsComplementCompBip.disjoint {U : Set V} {F : SimpleGraph U} {C : F.ConnectedComponent}
    {XY : Set V × Set V} (h : IsComplementCompBip F C XY) :
    Disjoint XY.1 XY.2 := h.2.1

/-- Balance `XY.1.ncard = XY.2.ncard` for `IsComplementCompBip`. -/
theorem IsComplementCompBip.ncard_eq {U : Set V} {F : SimpleGraph U} {C : F.ConnectedComponent}
    {XY : Set V × Set V} (h : IsComplementCompBip F C XY) :
    XY.1.ncard = XY.2.ncard := h.2.2.2

/-- Swapping `(X, Y)` to `(Y, X)` preserves `IsComplementCompBip`. -/
theorem IsComplementCompBip.swap {U : Set V} {F : SimpleGraph U} {C : F.ConnectedComponent}
    {XY : Set V × Set V} (h : IsComplementCompBip F C XY) :
    IsComplementCompBip F C XY.swap :=
  ⟨Set.union_comm _ _ ▸ h.1, h.2.1.symm, fun _ _ hadj ↦ (h.2.2.1 hadj).symm, h.2.2.2.symm⟩

/-- Every bipartite connected component `C` of a finite component-regular `[1, 2]`-factor `F`
admits a balanced ambient bipartition `XY` placing a prescribed vertex `u₀ ∈ C.supp` in `XY.1`. -/
theorem exists_pointed_isComplementCompBip [Finite V] {U : Set V} {H F : SimpleGraph U}
    (hF : H.IsComponentRegularFactor F 1 2) (C : F.ConnectedComponent)
    (hbipC : (F.induce C.supp).IsBipartite) {u₀ : U} (hu₀ : u₀ ∈ C.supp) :
    ∃ XY : Set V × Set V, IsComplementCompBip F C XY ∧ u₀.1 ∈ XY.1 := by
  obtain ⟨X_U, Y_U, huniv, hdisj, hbip, hcard, hu₀X⟩ :=
    exists_pointed_bipartition_of_isBipartite hF C hbipC hu₀
  refine ⟨(Subtype.val '' X_U, Subtype.val '' Y_U), ⟨?_,
    Set.disjoint_image_of_injective Subtype.val_injective hdisj, ?_, ?_⟩, ⟨u₀, hu₀X, rfl⟩⟩
  · rw [← Set.image_union, huniv]
  · intro a b hab
    obtain ⟨x, y, hxy, rfl, rfl⟩ := ((F.induce C.supp).map_adj _ a b).mp hab
    rcases hbip hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    exacts [.inl ⟨⟨x.1, hx, rfl⟩, ⟨y.1, hy, rfl⟩⟩, .inr ⟨⟨x.1, hx, rfl⟩, ⟨y.1, hy, rfl⟩⟩]
  · rw [Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_image_of_injective _ Subtype.val_injective, hcard]

private lemma goodEvenTree_contradicts_max [Finite V] {G : SimpleGraph V} {T T' : G.Subgraph}
    {F : SimpleGraph ↑T.vertsᶜ} {S : Set F.ConnectedComponent}
    (hmax : ∀ T'' : G.Subgraph, IsGoodEvenTree T'' → T''.verts.ncard ≤ T.verts.ncard)
    (hF : (G.induce T.vertsᶜ).IsComponentRegularFactor F 1 2)
    (hS_ne : S.Nonempty)
    (hverts : T'.verts = T.verts ∪ ⋃ C ∈ S, compSet C)
    (heven : IsEvenTree T'.coe) : False := by
  have hsub : T.verts ⊆ T'.verts := hverts ▸ Set.subset_union_left
  have hclosed : ∀ ⦃x y : ↑T.vertsᶜ⦄, x.1 ∈ T'.verts → F.Reachable x y → y.1 ∈ T'.verts := by
    intro x y hx hxy
    rw [hverts] at hx ⊢
    rcases hx with hxT | hxS
    · exact (x.2 hxT).elim
    · obtain ⟨C, hC_S, u, hu_C, hux⟩ := Set.mem_iUnion₂.mp hxS
      obtain rfl : u = x := Subtype.ext hux
      exact .inr (Set.mem_biUnion hC_S ⟨y, hu_C ▸ ConnectedComponent.sound hxy.symm, rfl⟩)
  have hgood' : IsGoodEvenTree T' :=
    isGoodEvenTree_of_subset_of_reachable_closed heven hF hsub hclosed
  obtain ⟨C₀, hC₀_S⟩ := hS_ne
  obtain ⟨u₀, hu₀⟩ := C₀.nonempty_supp
  have hssub : T.verts ⊂ T'.verts :=
    ⟨hsub, fun hrev ↦ u₀.2 (hrev (hverts ▸ .inr (Set.mem_biUnion hC₀_S ⟨u₀, hu₀, rfl⟩)))⟩
  exact lt_irrefl _ ((Set.ncard_lt_ncard hssub (Set.toFinite _)).trans_le (hmax T' hgood'))

private lemma two_le_ncard_right_of_leaf_subset [Finite V] {G : SimpleGraph V} {T : G.Subgraph}
    {X₀ Y₀ : Set V} (hTree : T.coe.IsTree) (hbip : IsBipartiteOn T X₀ Y₀)
    (hleaves : ∀ u ∈ T.verts, (T.neighborSet u).ncard = 1 → u ∈ X₀)
    {x₀ : V} (hx₀ : x₀ ∈ X₀) :
    ∀ y ∈ Y₀, 2 ≤ (T.neighborSet y).ncard := by
  intro y hyY
  have hyT : y ∈ T.verts := hbip.right_subset_verts hyY
  have hxT : x₀ ∈ T.verts := hbip.left_subset_verts hx₀
  have hyx_ne : (⟨y, hyT⟩ : T.verts) ≠ ⟨x₀, hxT⟩ := fun heq ↦ by
    have hyx : y = x₀ := congrArg Subtype.val heq
    exact Set.disjoint_left.mp hbip.disjoint (hyx ▸ hx₀) hyY
  obtain ⟨p⟩ := hTree.connected ⟨y, hyT⟩ ⟨x₀, hxT⟩
  have hpos : 0 < (T.neighborSet y).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨(p.snd : V), p.adj_snd (Walk.not_nil_of_ne hyx_ne)⟩
  have hne1 : (T.neighborSet y).ncard ≠ 1 := fun h1 ↦
    Set.disjoint_left.mp hbip.disjoint (hleaves y hyT h1) hyY
  omega

end ComplementComponentHelpers

/-! ### 1. Boundary-Edge Exclusions for Maximal Good Even Trees -/

/-- **Boundary-edge claim for vertex-maximal non-spanning good even trees**: if `T` is a good even
tree of maximum vertex cardinality in a finite connected graph `G`, `T` is not spanning, and
`(X₀, Y₀)` is a bipartition of `T` such that `X₀` contains every vertex of `T` of neighbor-set
`ncard` equal to `1`, then no edge of `G` joins `X₀` to `T.vertsᶜ` and at least one edge of `G`
joins `Y₀` to `T.vertsᶜ`. -/
theorem not_adj_left_and_exists_adj_right_of_maximal_isGoodEvenTree {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {T : G.Subgraph} (hT : IsGoodEvenTree T)
    (hmax : ∀ T' : G.Subgraph, IsGoodEvenTree T' → T'.verts.ncard ≤ T.verts.ncard)
    (hnotspan : ¬ T.IsSpanning) {X₀ Y₀ : Set V} (hbip₀ : IsBipartiteOn T X₀ Y₀)
    (hleaves : ∀ u ∈ T.verts, (T.neighborSet u).ncard = 1 → u ∈ X₀) :
    (∀ x ∈ X₀, ∀ w ∉ T.verts, ¬ G.Adj x w) ∧ (∃ y ∈ Y₀, ∃ w ∉ T.verts, G.Adj y w) := by
  obtain ⟨F, hF⟩ := hT.exists_isComponentRegularFactor
  have hno_X₀ : ∀ x ∈ X₀, ∀ w ∉ T.verts, ¬ G.Adj x w := by
    intro x hxX w hw_not hadj_xw
    have hxT : x ∈ T.verts := hbip₀.left_subset_verts hxX
    have hY₀_deg : ∀ y ∈ Y₀, 2 ≤ (T.neighborSet y).ncard :=
      two_le_ncard_right_of_leaf_subset hT.isTree hbip₀ hleaves hxX
    let w' : ↑T.vertsᶜ := ⟨w, hw_not⟩
    let C := F.connectedComponentMk w'
    have hw_C : w' ∈ C.supp := rfl
    have hdisj_TC : Disjoint T.verts (compSet C) := compSet_disjoint C
    by_cases hC_bip : (F.induce C.supp).IsBipartite
    · obtain ⟨XY, hXY, hw_X⟩ := exists_pointed_isComplementCompBip hF C hC_bip hw_C
      have hXY' := hXY.swap
      have hw_Y : w ∈ XY.swap.2 := hw_X
      obtain ⟨T_C, hverts_C, hTree_C, hbip_C, hw_deg1, hYC_deg⟩ :=
        exists_subgraph_bipartiteComp_minus_one
          (compGraph_le_induce hF.le C) (compGraph_connected hF C)
          (compGraph_deg_dichotomy hF C) hXY'.1 hXY'.2.1 hXY'.2.2.1 hw_Y
      have hdisj_T_TC : Disjoint T.verts T_C.verts := hverts_C ▸ hdisj_TC
      have hw_TC : w ∈ T_C.verts := hbip_C.right_subset_verts hw_Y
      let J := bridgeJoin T T_C hxT hw_TC hadj_xw
      have hJ_bip : IsBipartiteOn J (X₀ ∪ XY.swap.1) (Y₀ ∪ XY.swap.2) :=
        isBipartiteOn_bridgeJoin hdisj_T_TC hxT hw_TC hadj_xw hbip₀ hbip_C (.inl ⟨hxX, hw_Y⟩)
      have heven : IsEvenTree J.coe := by
        refine isEvenTree_coe_of_isBipartiteOn
          (isTree_coe_bridgeJoin hdisj_T_TC hxT hw_TC hadj_xw hT.isTree hTree_C)
          hJ_bip fun y hy ↦ ?_
        rcases hy with hy₀ | hyC
        · have hyx_ne : y ≠ x := fun h ↦ Set.disjoint_left.mp hbip₀.disjoint (h ▸ hxX) hy₀
          rw [ncard_neighborSet_bridgeJoin_of_mem_left hdisj_T_TC hxT hw_TC hadj_xw
            (hbip₀.right_subset_verts hy₀) hyx_ne]
          exact hY₀_deg y hy₀
        · by_cases hyw : y = w
          · subst hyw
            rw [ncard_neighborSet_bridgeJoin_snd hdisj_T_TC hxT hw_TC hadj_xw
              (Set.toFinite _), hw_deg1]
          · rw [ncard_neighborSet_bridgeJoin_of_mem_right hdisj_T_TC hxT hw_TC hadj_xw
              (hbip_C.right_subset_verts hyC) hyw, hYC_deg y hyC hyw]
      have hJ_verts : J.verts =
          T.verts ∪ ⋃ C' ∈ ({C} : Set F.ConnectedComponent), compSet C' := by
        simp [J, hverts_C]
      exact goodEvenTree_contradicts_max hmax hF (Set.singleton_nonempty C) hJ_verts heven
    · obtain ⟨hnbip_CG, hdeg2_CG⟩ := compGraph_deg_two_of_not_isBipartite hF C hC_bip
      obtain ⟨T_C, X_C, Y_C, hverts_C, hTree_C, hbip_C, hw_YC, hYC_deg⟩ :=
        exists_subgraph_oddCycle_internal_side (compGraph_le_induce hF.le C)
          (compGraph_connected hF C) hdeg2_CG hnbip_CG (compEquiv C ⟨w', hw_C⟩)
      have hdisj_T_TC : Disjoint T.verts T_C.verts := hverts_C ▸ hdisj_TC
      have hw_YC' : w ∈ Y_C := hw_YC
      have hw_TC : w ∈ T_C.verts := hbip_C.right_subset_verts hw_YC'
      let J := bridgeJoin T T_C hxT hw_TC hadj_xw
      have hJ_bip : IsBipartiteOn J (X₀ ∪ X_C) (Y₀ ∪ Y_C) :=
        isBipartiteOn_bridgeJoin hdisj_T_TC hxT hw_TC hadj_xw hbip₀ hbip_C (.inl ⟨hxX, hw_YC'⟩)
      have heven : IsEvenTree J.coe := by
        refine isEvenTree_coe_of_isBipartiteOn
          (isTree_coe_bridgeJoin hdisj_T_TC hxT hw_TC hadj_xw hT.isTree hTree_C)
          hJ_bip fun y hy ↦ ?_
        rcases hy with hy₀ | hyC
        · have hyx_ne : y ≠ x := fun h ↦ Set.disjoint_left.mp hbip₀.disjoint (h ▸ hxX) hy₀
          rw [ncard_neighborSet_bridgeJoin_of_mem_left hdisj_T_TC hxT hw_TC hadj_xw
            (hbip₀.right_subset_verts hy₀) hyx_ne]
          exact hY₀_deg y hy₀
        · by_cases hyw : y = w
          · subst hyw
            rw [ncard_neighborSet_bridgeJoin_snd hdisj_T_TC hxT hw_TC hadj_xw
              (Set.toFinite _), hYC_deg y hw_YC']
            omega
          · rw [ncard_neighborSet_bridgeJoin_of_mem_right hdisj_T_TC hxT hw_TC hadj_xw
              (hbip_C.right_subset_verts hyC) hyw, hYC_deg y hyC]
      have hJ_verts : J.verts =
          T.verts ∪ ⋃ C' ∈ ({C} : Set F.ConnectedComponent), compSet C' := by
        simp [J, hverts_C]
      exact goodEvenTree_contradicts_max hmax hF (Set.singleton_nonempty C) hJ_verts heven
  refine ⟨hno_X₀, ?_⟩
  obtain ⟨v₀, hv₀⟩ := hT.verts_nonempty
  have hcompl_ne : ∃ w₀ : V, w₀ ∉ T.verts := by by_contra! hall; exact hnotspan hall
  obtain ⟨w₀, hw₀⟩ := hcompl_ne
  obtain ⟨p⟩ := hconn v₀ w₀
  have hwalk_cross : ∀ {a b : V}, G.Walk a b → a ∈ T.verts → b ∉ T.verts →
      ∃ u ∈ T.verts, ∃ z ∉ T.verts, G.Adj u z := by
    intro a b q ha hb
    induction q with
    | nil => exact (hb ha).elim
    | @cons u m _ hum q' ih =>
      by_cases hm : m ∈ T.verts
      exacts [ih hm hb, ⟨u, ha, m, hm, hum⟩]
  obtain ⟨u, huT, z, hz_not, huz⟩ := hwalk_cross p hv₀ hw₀
  rcases (hbip₀.union_eq.symm ▸ huT : u ∈ X₀ ∪ Y₀) with huX | huY
  exacts [(hno_X₀ u huX z hz_not huz).elim, ⟨u, huY, z, hz_not, huz⟩]

/-- Every edge leaving `Y₀` from a vertex-maximal good even tree `T` enters a bipartite connected
component of the complement `{1, 2}`-factor `F`. -/
theorem not_adj_right_oddComponent_of_maximal_isGoodEvenTree {V : Type*} [Finite V]
    {G : SimpleGraph V} {T : G.Subgraph} {X₀ Y₀ : Set V} {F : SimpleGraph ↑T.vertsᶜ}
    (hmax : ∀ T' : G.Subgraph, IsGoodEvenTree T' → T'.verts.ncard ≤ T.verts.ncard)
    (hTree₀ : T.coe.IsTree) (hbip₀ : IsBipartiteOn T X₀ Y₀)
    (hY₀_deg : ∀ y ∈ Y₀, 2 ≤ (T.neighborSet y).ncard)
    (hF : (G.induce T.vertsᶜ).IsComponentRegularFactor F 1 2)
    {y : V} (hyY : y ∈ Y₀) (u : ↑T.vertsᶜ) (hadj_yu : G.Adj y u.1) :
    (F.induce (F.connectedComponentMk u).supp).IsBipartite := by
  by_contra hoddC
  let C := F.connectedComponentMk u
  obtain ⟨hnbip_CG, hdeg2_CG⟩ := compGraph_deg_two_of_not_isBipartite hF C hoddC
  obtain ⟨T_C, X_C, Y_C, hverts_C, hTree_C, hbip_C, hu_XC, hYC_deg⟩ :=
    exists_subgraph_oddCycle_leaf_side (compGraph_le_induce hF.le C)
      (compGraph_connected hF C) hdeg2_CG hnbip_CG (compEquiv C ⟨u, rfl⟩)
  have hdisj_T_TC : Disjoint T.verts T_C.verts := hverts_C ▸ compSet_disjoint C
  have hyT : y ∈ T.verts := hbip₀.right_subset_verts hyY
  have hu_XC' : u.1 ∈ X_C := hu_XC
  have hu_TC : u.1 ∈ T_C.verts := hbip_C.left_subset_verts hu_XC'
  let J := bridgeJoin T T_C hyT hu_TC hadj_yu
  have hJ_bip : IsBipartiteOn J (X₀ ∪ X_C) (Y₀ ∪ Y_C) :=
    isBipartiteOn_bridgeJoin hdisj_T_TC hyT hu_TC hadj_yu hbip₀ hbip_C (.inr ⟨hyY, hu_XC'⟩)
  have heven : IsEvenTree J.coe := by
    refine isEvenTree_coe_of_isBipartiteOn
      (isTree_coe_bridgeJoin hdisj_T_TC hyT hu_TC hadj_yu hTree₀ hTree_C) hJ_bip fun z hz ↦ ?_
    rcases hz with hz₀ | hzC
    · by_cases hzy : z = y
      · subst hzy
        rw [ncard_neighborSet_bridgeJoin_fst hdisj_T_TC hyT hu_TC hadj_yu (Set.toFinite _)]
        have h2 := hY₀_deg z hyY; omega
      · rw [ncard_neighborSet_bridgeJoin_of_mem_left hdisj_T_TC hyT hu_TC hadj_yu
          (hbip₀.right_subset_verts hz₀) hzy]
        exact hY₀_deg z hz₀
    · have hzu_ne : z ≠ u.1 := fun h ↦ Set.disjoint_left.mp hbip_C.disjoint (h ▸ hu_XC') hzC
      rw [ncard_neighborSet_bridgeJoin_of_mem_right hdisj_T_TC hyT hu_TC hadj_yu
        (hbip_C.right_subset_verts hzC) hzu_ne, hYC_deg z hzC]
  have hJ_verts : J.verts = T.verts ∪ ⋃ C' ∈ ({C} : Set F.ConnectedComponent), compSet C' := by
    simp [J, hverts_C]
  exact goodEvenTree_contradicts_max hmax hF (Set.singleton_nonempty C) hJ_verts heven

/-! ### 2. Additive Component Chains and Surgery Engines -/

section AdditiveChainHelpers

variable {V : Type*}

/-- Subtype of bipartite connected components (edges and even cycles) of a factor `F`. -/
abbrev EvenComp {U : Set V} (F : SimpleGraph U) : Type _ :=
  {C : F.ConnectedComponent // (F.induce C.supp).IsBipartite}

/-- An injective sequence `f : Fin (m + 1) → EvenComp F` is an **additive chain** ending at
`e_end` if `f 0` receives an edge from `Y₀` into `(B (f 0)).1` and each step crosses from
`(B (f h)).2` to `(B (f (h + 1))).1`. -/
def AddChain (G : SimpleGraph V) {U : Set V} {F : SimpleGraph U} (Y₀ : Set V)
    (B : EvenComp F → Set V × Set V) (e_end : EvenComp F) (m : ℕ)
    (f : Fin (m + 1) → EvenComp F) : Prop :=
  Function.Injective f ∧ f (Fin.last m) = e_end ∧
    (∃ y₀ ∈ Y₀, ∃ x₁ ∈ (B (f 0)).1, G.Adj y₀ x₁) ∧
    ∀ h : Fin m, ∃ y ∈ (B (f h.castSucc)).2, ∃ x ∈ (B (f h.succ)).1, G.Adj y x

/-- Definitional expansion of `AddChain`. -/
theorem addChain_def (G : SimpleGraph V) {U : Set V} {F : SimpleGraph U} (Y₀ : Set V)
    (B : EvenComp F → Set V × Set V) (e_end : EvenComp F) (m : ℕ)
    (f : Fin (m + 1) → EvenComp F) :
    AddChain G Y₀ B e_end m f =
      (Function.Injective f ∧ f (Fin.last m) = e_end ∧
        (∃ y₀ ∈ Y₀, ∃ x₁ ∈ (B (f 0)).1, G.Adj y₀ x₁) ∧
        ∀ h : Fin m, ∃ y ∈ (B (f h.castSucc)).2, ∃ x ∈ (B (f h.succ)).1, G.Adj y x) := by rfl

@[simp, grind =]
theorem addChain_iff {G : SimpleGraph V} {U : Set V} {F : SimpleGraph U} {Y₀ : Set V}
    {B : EvenComp F → Set V × Set V} {e_end : EvenComp F} {m : ℕ}
    {f : Fin (m + 1) → EvenComp F} :
    AddChain G Y₀ B e_end m f ↔
      Function.Injective f ∧ f (Fin.last m) = e_end ∧
        (∃ y₀ ∈ Y₀, ∃ x₁ ∈ (B (f 0)).1, G.Adj y₀ x₁) ∧
        ∀ h : Fin m, ∃ y ∈ (B (f h.castSucc)).2, ∃ x ∈ (B (f h.succ)).1, G.Adj y x := by rfl

/-- A bipartite component `e_end` of `F` is **additive** with respect to `B` if there exists an
additive chain ending at `e_end`. -/
def AddReach (G : SimpleGraph V) {U : Set V} {F : SimpleGraph U} (Y₀ : Set V)
    (B : EvenComp F → Set V × Set V) (e_end : EvenComp F) : Prop :=
  ∃ (m : ℕ) (f : Fin (m + 1) → EvenComp F), AddChain G Y₀ B e_end m f

/-- Definitional expansion of `AddReach`. -/
theorem addReach_def (G : SimpleGraph V) {U : Set V} {F : SimpleGraph U} (Y₀ : Set V)
    (B : EvenComp F → Set V × Set V) (e_end : EvenComp F) :
    AddReach G Y₀ B e_end =
      ∃ (m : ℕ) (f : Fin (m + 1) → EvenComp F), AddChain G Y₀ B e_end m f := by rfl

@[simp, grind =]
theorem addReach_iff {G : SimpleGraph V} {U : Set V} {F : SimpleGraph U} {Y₀ : Set V}
    {B : EvenComp F → Set V × Set V} {e_end : EvenComp F} :
    AddReach G Y₀ B e_end ↔
      ∃ (m : ℕ) (f : Fin (m + 1) → EvenComp F), AddChain G Y₀ B e_end m f := by rfl

private lemma build_base_plus_erased_addChain [Finite V] {G : SimpleGraph V} {T : G.Subgraph}
    {X₀ Y₀ : Set V} {F : SimpleGraph ↑T.vertsᶜ} {B : EvenComp F → Set V × Set V}
    (hB : ∀ e : EvenComp F, IsComplementCompBip F e.1 (B e))
    (hTree₀ : T.coe.IsTree) (hbip₀ : IsBipartiteOn T X₀ Y₀)
    (hY₀_deg : ∀ y ∈ Y₀, 2 ≤ (T.neighborSet y).ncard)
    (hF : (G.induce T.vertsᶜ).IsComponentRegularFactor F 1 2)
    {e_p : EvenComp F} {m : ℕ} {f : Fin (m + 1) → EvenComp F}
    (hchain : AddChain G Y₀ B e_p m f) {y_p : V} (hy_p : y_p ∈ (B e_p).2) :
    ∃ T₁ : G.Subgraph,
      T₁.verts = T.verts ∪ ((⋃ i, compSet (f i).1) \ {y_p}) ∧ T₁.coe.IsTree ∧
      IsBipartiteOn T₁ (X₀ ∪ ⋃ i, (B (f i)).1) (Y₀ ∪ ((⋃ i, (B (f i)).2) \ {y_p})) ∧
      ∀ y ∈ Y₀ ∪ ((⋃ i, (B (f i)).2) \ {y_p}), 2 ≤ (T₁.neighborSet y).ncard := by
  rcases hchain with ⟨hinj, hf_last, ⟨y₀, hy₀, x₁, hx₁, hadj₀⟩, hsteps⟩
  choose yStep hyStep xStep hxStep hadjStep using hsteps
  have hy_p_last : y_p ∈ (B (f (Fin.last m))).2 := hf_last.symm ▸ hy_p
  obtain ⟨T_c, hverts_c, hTree_c, hbip_c, hYc_deg⟩ :=
    exists_subgraph_erased_bipartite_chain
      (S := fun i ↦ compSet (f i).1) (X := fun i ↦ (B (f i)).1) (Y := fun i ↦ (B (f i)).2)
      (F := fun i ↦ compGraph (f i).1)
      (fun i j hij ↦ compSet_pairwise_disjoint (Subtype.coe_injective.ne (hinj.ne hij)))
      (fun i ↦ compGraph_le_induce hF.le (f i).1)
      (fun i ↦ compGraph_connected hF (f i).1)
      (fun i ↦ compGraph_deg_dichotomy hF (f i).1)
      (fun i ↦ (hB (f i)).1) (fun i ↦ (hB (f i)).2.1) (fun i ↦ (hB (f i)).2.2.1)
      hyStep hxStep hadjStep hy_p_last
  have hdisj : Disjoint T.verts T_c.verts := by
    rw [hverts_c]
    exact (Set.disjoint_iUnion_right.mpr fun i ↦ compSet_disjoint (f i).1).mono_right
      Set.sdiff_subset
  have hy₀_T : y₀ ∈ T.verts := hbip₀.right_subset_verts hy₀
  have hx₁_X : x₁ ∈ ⋃ i, (B (f i)).1 := Set.mem_iUnion.mpr ⟨0, hx₁⟩
  have hx₁_Tc : x₁ ∈ T_c.verts := hbip_c.left_subset_verts hx₁_X
  let J := bridgeJoin T T_c hy₀_T hx₁_Tc hadj₀
  refine ⟨J, by rw [bridgeJoin_verts, hverts_c],
    isTree_coe_bridgeJoin hdisj hy₀_T hx₁_Tc hadj₀ hTree₀ hTree_c,
    isBipartiteOn_bridgeJoin hdisj hy₀_T hx₁_Tc hadj₀ hbip₀ hbip_c (.inr ⟨hy₀, hx₁_X⟩), ?_⟩
  rintro y (hyY₀ | hyYc)
  · by_cases hyy₀ : y = y₀
    · subst hyy₀
      rw [ncard_neighborSet_bridgeJoin_fst hdisj hy₀_T hx₁_Tc hadj₀ (Set.toFinite _)]
      have h2 := hY₀_deg y hyY₀; omega
    · rw [ncard_neighborSet_bridgeJoin_of_mem_left hdisj hy₀_T hx₁_Tc hadj₀
        (hbip₀.right_subset_verts hyY₀) hyy₀]
      exact hY₀_deg y hyY₀
  · have hy_ne_x₁ : y ≠ x₁ := fun h ↦ Set.disjoint_left.mp hbip_c.disjoint (h ▸ hx₁_X) hyYc
    rw [ncard_neighborSet_bridgeJoin_of_mem_right hdisj hy₀_T hx₁_Tc hadj₀
      (hbip_c.right_subset_verts hyYc) hy_ne_x₁]
    exact hYc_deg y hyYc

private lemma build_base_plus_open_addChain [Finite V] {G : SimpleGraph V} {T : G.Subgraph}
    {X₀ Y₀ : Set V} {F : SimpleGraph ↑T.vertsᶜ} {B : EvenComp F → Set V × Set V}
    (hB : ∀ e : EvenComp F, IsComplementCompBip F e.1 (B e))
    (hTree₀ : T.coe.IsTree) (hbip₀ : IsBipartiteOn T X₀ Y₀)
    (hY₀_deg : ∀ y ∈ Y₀, 2 ≤ (T.neighborSet y).ncard)
    (hF : (G.induce T.vertsᶜ).IsComponentRegularFactor F 1 2)
    {e_p : EvenComp F} {m : ℕ} {f : Fin (m + 1) → EvenComp F}
    (hchain : AddChain G Y₀ B e_p m f) {y_p : V} (hy_p : y_p ∈ (B e_p).2) :
    ∃ T₁ : G.Subgraph,
      T₁.verts = T.verts ∪ ⋃ i, compSet (f i).1 ∧ T₁.coe.IsTree ∧
      IsBipartiteOn T₁ (X₀ ∪ ⋃ i, (B (f i)).1) (Y₀ ∪ ⋃ i, (B (f i)).2) ∧
      (T₁.neighborSet y_p).ncard = 1 ∧
      ∀ y ∈ (Y₀ ∪ ⋃ i, (B (f i)).2) \ {y_p}, 2 ≤ (T₁.neighborSet y).ncard := by
  rcases hchain with ⟨hinj, hf_last, ⟨y₀, hy₀, x₁, hx₁, hadj₀⟩, hsteps⟩
  choose yStep hyStep xStep hxStep hadjStep using hsteps
  have hy_p_last : y_p ∈ (B (f (Fin.last m))).2 := hf_last.symm ▸ hy_p
  obtain ⟨T_c, hverts_c, hTree_c, hbip_c, hyp_deg1, hYc_deg⟩ :=
    exists_subgraph_open_bipartite_chain
      (S := fun i ↦ compSet (f i).1) (X := fun i ↦ (B (f i)).1) (Y := fun i ↦ (B (f i)).2)
      (F := fun i ↦ compGraph (f i).1)
      (fun i j hij ↦ compSet_pairwise_disjoint (Subtype.coe_injective.ne (hinj.ne hij)))
      (fun i ↦ compGraph_le_induce hF.le (f i).1)
      (fun i ↦ compGraph_connected hF (f i).1)
      (fun i ↦ compGraph_deg_dichotomy hF (f i).1)
      (fun i ↦ (hB (f i)).1) (fun i ↦ (hB (f i)).2.1) (fun i ↦ (hB (f i)).2.2.1)
      hyStep hxStep hadjStep hy_p_last
  have hdisj : Disjoint T.verts T_c.verts := by
    rw [hverts_c]; exact Set.disjoint_iUnion_right.mpr fun i ↦ compSet_disjoint (f i).1
  have hy₀_T : y₀ ∈ T.verts := hbip₀.right_subset_verts hy₀
  have hx₁_X : x₁ ∈ ⋃ i, (B (f i)).1 := Set.mem_iUnion.mpr ⟨0, hx₁⟩
  have hx₁_Tc : x₁ ∈ T_c.verts := hbip_c.left_subset_verts hx₁_X
  let J := bridgeJoin T T_c hy₀_T hx₁_Tc hadj₀
  have hyp_Yc : y_p ∈ ⋃ i, (B (f i)).2 := Set.mem_iUnion.mpr ⟨Fin.last m, hy_p_last⟩
  have hyp_ne_x₁ : y_p ≠ x₁ := fun h ↦ Set.disjoint_left.mp hbip_c.disjoint (h ▸ hx₁_X) hyp_Yc
  refine ⟨J, by rw [bridgeJoin_verts, hverts_c],
    isTree_coe_bridgeJoin hdisj hy₀_T hx₁_Tc hadj₀ hTree₀ hTree_c,
    isBipartiteOn_bridgeJoin hdisj hy₀_T hx₁_Tc hadj₀ hbip₀ hbip_c (.inr ⟨hy₀, hx₁_X⟩), ?_, ?_⟩
  · rw [ncard_neighborSet_bridgeJoin_of_mem_right hdisj hy₀_T hx₁_Tc hadj₀
      (hbip_c.right_subset_verts hyp_Yc) hyp_ne_x₁, hyp_deg1]
  · rintro y ⟨hyY₀ | hyYc, hy_ne_yp⟩
    · by_cases hyy₀ : y = y₀
      · subst hyy₀
        rw [ncard_neighborSet_bridgeJoin_fst hdisj hy₀_T hx₁_Tc hadj₀ (Set.toFinite _)]
        have h2 := hY₀_deg y hyY₀; omega
      · rw [ncard_neighborSet_bridgeJoin_of_mem_left hdisj hy₀_T hx₁_Tc hadj₀
          (hbip₀.right_subset_verts hyY₀) hyy₀]
        exact hY₀_deg y hyY₀
    · have hy_ne_x₁ : y ≠ x₁ := fun h ↦ Set.disjoint_left.mp hbip_c.disjoint (h ▸ hx₁_X) hyYc
      rw [ncard_neighborSet_bridgeJoin_of_mem_right hdisj hy₀_T hx₁_Tc hadj₀
        (hbip_c.right_subset_verts hyYc) hy_ne_x₁]
      exact hYc_deg y ⟨hyYc, hy_ne_yp⟩

/-- **Erased-chain chord surgery**: if an additive chain ending at `e_p` has a vertex
`y_p ∈ (B e_p).2` adjacent in `G` to any vertex `y_anchor ∈ Y₀ ∪ ((⋃ i, (B (f i)).2) \ {y_p})`,
erasing `y_p` from the chain and reattaching `y_p` as a pendant leaf to `y_anchor` constructs a
strictly larger good even tree, contradicting maximality of `T`. -/
theorem contradict_max_via_erased_addChain_chord [Finite V] {G : SimpleGraph V}
    {T : G.Subgraph} {X₀ Y₀ : Set V} {F : SimpleGraph ↑T.vertsᶜ}
    {B : EvenComp F → Set V × Set V}
    (hB : ∀ e : EvenComp F, IsComplementCompBip F e.1 (B e))
    (hmax : ∀ T' : G.Subgraph, IsGoodEvenTree T' → T'.verts.ncard ≤ T.verts.ncard)
    (hTree₀ : T.coe.IsTree) (hbip₀ : IsBipartiteOn T X₀ Y₀)
    (hY₀_deg : ∀ y ∈ Y₀, 2 ≤ (T.neighborSet y).ncard)
    (hF : (G.induce T.vertsᶜ).IsComponentRegularFactor F 1 2)
    {e_p : EvenComp F} {m : ℕ} {f : Fin (m + 1) → EvenComp F}
    (hchain : AddChain G Y₀ B e_p m f)
    {y_p y_anchor : V} (hy_p : y_p ∈ (B e_p).2)
    (hy_anchor : y_anchor ∈ Y₀ ∪ ((⋃ i, (B (f i)).2) \ {y_p}))
    (hadj : G.Adj y_anchor y_p) : False := by
  obtain ⟨T₁, hverts₁, hTree₁, hbip₁, hY₁_deg⟩ :=
    build_base_plus_erased_addChain hB hTree₀ hbip₀ hY₀_deg hF hchain hy_p
  have hy_p_in_comp : y_p ∈ ⋃ i, compSet (f i).1 :=
    Set.mem_iUnion.mpr ⟨Fin.last m,
      (hB (f (Fin.last m))).1 ▸ .inr (hchain.2.1.symm ▸ hy_p)⟩
  have hy_p_not_T : y_p ∉ T.verts :=
    Set.disjoint_right.mp (Set.disjoint_iUnion_right.mpr fun i ↦ compSet_disjoint (f i).1)
      hy_p_in_comp
  have hy_p_not_T₁ : y_p ∉ T₁.verts := by
    rw [hverts₁]; rintro (hT | hC); exacts [hy_p_not_T hT, hC.2 rfl]
  have hy_anc_T₁ : y_anchor ∈ T₁.verts := hbip₁.right_subset_verts hy_anchor
  have hy_anc_deg : 2 ≤ (T₁.neighborSet y_anchor).ncard := hY₁_deg y_anchor hy_anchor
  let T' := attachLeaf T₁ hy_anc_T₁ hy_p_not_T₁ hadj
  have heven : IsEvenTree T'.coe :=
    isEvenTree_coe_attachLeaf hy_anc_T₁ hy_p_not_T₁ hadj hTree₁ hbip₁ hy_anchor
      (by omega) (fun y hy ↦ hY₁_deg y hy.1)
  let S_comps : Set F.ConnectedComponent := Set.range fun i ↦ (f i).1
  have hT'_verts : T'.verts = T.verts ∪ ⋃ C ∈ S_comps, compSet C := by
    rw [attachLeaf_verts, hverts₁]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_iUnion, S_comps, Set.mem_range]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with hzp | hT | ⟨⟨i, hi⟩, _⟩
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hzp.symm ▸ hy_p_in_comp)
        exact .inr ⟨(f i).1, ⟨i, rfl⟩, hi⟩
      · exact .inl hT
      · exact .inr ⟨(f i).1, ⟨i, rfl⟩, hi⟩
    · by_cases hzp : z = y_p
      · exact .inl hzp
      · refine .inr ?_
        rcases h with hT | ⟨_, ⟨i, rfl⟩, hi⟩
        exacts [.inl hT, .inr ⟨⟨i, hi⟩, hzp⟩]
  exact goodEvenTree_contradicts_max hmax hF (Set.range_nonempty _) hT'_verts heven

/-- **Open-chain odd-cycle surgery**: if an additive chain ending at `e_p` has an edge from
`y_p ∈ (B e_p).2` to a vertex `z'` in a nonbipartite connected component `C_j` of `F`, gluing the
open additive chain at `y_p` to the leaf-side odd-cycle subtree of `C_j` constructs a strictly
larger good even tree, contradicting maximality of `T`. -/
theorem contradict_max_via_open_addChain_oddCycle [Finite V] {G : SimpleGraph V}
    {T : G.Subgraph} {X₀ Y₀ : Set V} {F : SimpleGraph ↑T.vertsᶜ}
    {B : EvenComp F → Set V × Set V}
    (hB : ∀ e : EvenComp F, IsComplementCompBip F e.1 (B e))
    (hmax : ∀ T' : G.Subgraph, IsGoodEvenTree T' → T'.verts.ncard ≤ T.verts.ncard)
    (hTree₀ : T.coe.IsTree) (hbip₀ : IsBipartiteOn T X₀ Y₀)
    (hY₀_deg : ∀ y ∈ Y₀, 2 ≤ (T.neighborSet y).ncard)
    (hF : (G.induce T.vertsᶜ).IsComponentRegularFactor F 1 2)
    {e_p : EvenComp F} {m : ℕ} {f : Fin (m + 1) → EvenComp F}
    (hchain : AddChain G Y₀ B e_p m f)
    {y_p : V} (hy_p : y_p ∈ (B e_p).2) (z' : ↑T.vertsᶜ)
    (hCj_nbip : ¬ (F.induce (F.connectedComponentMk z').supp).IsBipartite)
    (hadj_pz : G.Adj y_p z'.1) : False := by
  let C_j := F.connectedComponentMk z'
  obtain ⟨T₁, hverts₁, hTree₁, hbip₁, hyp_deg1, hY₁_deg⟩ :=
    build_base_plus_open_addChain hB hTree₀ hbip₀ hY₀_deg hF hchain hy_p
  obtain ⟨hnbip_CG, hdeg2_CG⟩ := compGraph_deg_two_of_not_isBipartite hF C_j hCj_nbip
  obtain ⟨T₂, X₂, Y₂, hverts₂, hTree₂, hbip₂, hz_X₂, hY₂_deg⟩ :=
    exists_subgraph_oddCycle_leaf_side (compGraph_le_induce hF.le C_j)
      (compGraph_connected hF C_j) hdeg2_CG hnbip_CG (compEquiv C_j ⟨z', rfl⟩)
  have hdisj_12 : Disjoint T₁.verts T₂.verts := by
    rw [hverts₁, hverts₂]
    exact Disjoint.union_left (compSet_disjoint C_j)
      (Set.disjoint_iUnion_left.mpr fun i ↦ compSet_pairwise_disjoint fun heq ↦
        hCj_nbip (show (F.induce C_j.supp).IsBipartite from heq ▸ (f i).2))
  have hyp_Y₁ : y_p ∈ Y₀ ∪ ⋃ i, (B (f i)).2 :=
    .inr (Set.mem_iUnion.mpr ⟨Fin.last m, hchain.2.1.symm ▸ hy_p⟩)
  have hyp_T₁ : y_p ∈ T₁.verts := hbip₁.right_subset_verts hyp_Y₁
  have hz_X₂' : z'.1 ∈ X₂ := hz_X₂
  have hz_T₂ : z'.1 ∈ T₂.verts := hbip₂.left_subset_verts hz_X₂'
  let J := bridgeJoin T₁ T₂ hyp_T₁ hz_T₂ hadj_pz
  have hJ_bip : IsBipartiteOn J ((X₀ ∪ ⋃ i, (B (f i)).1) ∪ X₂) ((Y₀ ∪ ⋃ i, (B (f i)).2) ∪ Y₂) :=
    isBipartiteOn_bridgeJoin hdisj_12 hyp_T₁ hz_T₂ hadj_pz hbip₁ hbip₂ (.inr ⟨hyp_Y₁, hz_X₂'⟩)
  have heven : IsEvenTree J.coe := by
    refine isEvenTree_coe_of_isBipartiteOn
      (isTree_coe_bridgeJoin hdisj_12 hyp_T₁ hz_T₂ hadj_pz hTree₁ hTree₂) hJ_bip fun y hy ↦ ?_
    rcases hy with hy₁ | hy₂
    · by_cases hy_eq_yp : y = y_p
      · subst hy_eq_yp
        rw [ncard_neighborSet_bridgeJoin_fst hdisj_12 hyp_T₁ hz_T₂ hadj_pz
          (Set.toFinite _), hyp_deg1]
      · rw [ncard_neighborSet_bridgeJoin_of_mem_left hdisj_12 hyp_T₁ hz_T₂
          hadj_pz (hbip₁.right_subset_verts hy₁) hy_eq_yp]
        exact hY₁_deg y ⟨hy₁, hy_eq_yp⟩
    · have hy_ne_z : y ≠ z'.1 := fun h ↦ Set.disjoint_left.mp hbip₂.disjoint (h ▸ hz_X₂') hy₂
      rw [ncard_neighborSet_bridgeJoin_of_mem_right hdisj_12 hyp_T₁ hz_T₂
        hadj_pz (hbip₂.right_subset_verts hy₂) hy_ne_z, hY₂_deg y hy₂]
  let S_comps : Set F.ConnectedComponent := insert C_j (Set.range fun i ↦ (f i).1)
  have hJ_verts : J.verts = T.verts ∪ ⋃ C ∈ S_comps, compSet C := by
    rw [bridgeJoin_verts, hverts₁, hverts₂]
    ext v
    simp only [Set.mem_union, Set.mem_iUnion, S_comps, Set.mem_insert_iff, Set.mem_range]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with (hT | ⟨i, hi⟩) | h2
      exacts [.inl hT, .inr ⟨(f i).1, .inr ⟨i, rfl⟩, hi⟩, .inr ⟨C_j, .inl rfl, h2⟩]
    · rcases h with hT | ⟨C', hC'_eq | ⟨i, rfl⟩, hv⟩
      exacts [.inl (.inl hT), .inr (hC'_eq ▸ hv), .inl (.inr ⟨i, hv⟩)]
  exact goodEvenTree_contradicts_max hmax hF (Set.insert_nonempty _ _) hJ_verts heven

/-- **Two-arm additive-chain surgery**: given an additive chain `f₁` to `e_p` and a
component-disjoint open bipartite chain `g` to `e_q` bridged from
`Y₀ ∪ ((⋃ i, (B (f₁ i)).2) \ {y_p})`, an ambient edge joining `y_q ∈ (B e_q).2` to
`y_p ∈ (B e_p).2` constructs a strictly larger good even tree, contradicting maximality of `T`. -/
theorem contradict_max_via_two_arm_addChains [Finite V] {G : SimpleGraph V}
    {T : G.Subgraph} {X₀ Y₀ : Set V} {F : SimpleGraph ↑T.vertsᶜ}
    {B : EvenComp F → Set V × Set V}
    (hB : ∀ e : EvenComp F, IsComplementCompBip F e.1 (B e))
    (hmax : ∀ T' : G.Subgraph, IsGoodEvenTree T' → T'.verts.ncard ≤ T.verts.ncard)
    (hTree₀ : T.coe.IsTree) (hbip₀ : IsBipartiteOn T X₀ Y₀)
    (hY₀_deg : ∀ y ∈ Y₀, 2 ≤ (T.neighborSet y).ncard)
    (hF : (G.induce T.vertsᶜ).IsComponentRegularFactor F 1 2)
    {e_p e_q : EvenComp F} {m₁ k : ℕ}
    {f₁ : Fin (m₁ + 1) → EvenComp F}
    {g : Fin (k + 1) → EvenComp F}
    (hchain₁ : AddChain G Y₀ B e_p m₁ f₁)
    (hg_inj : Function.Injective g)
    (hg_last : g (Fin.last k) = e_q)
    (hg_disj : ∀ t i, f₁ i ≠ g t)
    {yStep_g xStep_g : Fin k → V}
    (hyStep_g : ∀ t : Fin k, yStep_g t ∈ (B (g t.castSucc)).2)
    (hxStep_g : ∀ t : Fin k, xStep_g t ∈ (B (g t.succ)).1)
    (hadjStep_g : ∀ t : Fin k, G.Adj (yStep_g t) (xStep_g t))
    {y_br x_br y_p y_q : V}
    (hy_br : y_br ∈ Y₀ ∪ ((⋃ i, (B (f₁ i)).2) \ {y_p}))
    (hx_br : x_br ∈ (B (g 0)).1)
    (hadj_br : G.Adj y_br x_br)
    (hy_p : y_p ∈ (B e_p).2) (hy_q : y_q ∈ (B e_q).2)
    (hadj_qp : G.Adj y_q y_p) : False := by
  obtain ⟨T₁, hverts₁, hTree₁, hbip₁, hY₁_deg⟩ :=
    build_base_plus_erased_addChain hB hTree₀ hbip₀ hY₀_deg hF hchain₁ hy_p
  have hy_q_last : y_q ∈ (B (g (Fin.last k))).2 := hg_last.symm ▸ hy_q
  obtain ⟨T₂, hverts₂, hTree₂, hbip₂, hy_q_deg1, hY₂_deg⟩ :=
    exists_subgraph_open_bipartite_chain
      (S := fun t ↦ compSet (g t).1) (X := fun t ↦ (B (g t)).1) (Y := fun t ↦ (B (g t)).2)
      (F := fun t ↦ compGraph (g t).1)
      (fun t₁ t₂ hne ↦ compSet_pairwise_disjoint (Subtype.coe_injective.ne (hg_inj.ne hne)))
      (fun t ↦ compGraph_le_induce hF.le (g t).1)
      (fun t ↦ compGraph_connected hF (g t).1)
      (fun t ↦ compGraph_deg_dichotomy hF (g t).1)
      (fun t ↦ (hB (g t)).1) (fun t ↦ (hB (g t)).2.1) (fun t ↦ (hB (g t)).2.2.1)
      hyStep_g hxStep_g hadjStep_g hy_q_last
  have hdisj_f1_g : Disjoint (⋃ i, compSet (f₁ i).1) (⋃ t, compSet (g t).1) :=
    Set.disjoint_iUnion_left.mpr fun i ↦ Set.disjoint_iUnion_right.mpr fun t ↦
      compSet_pairwise_disjoint (Subtype.coe_injective.ne (hg_disj t i))
  have hdisj_T_g : Disjoint T.verts (⋃ t, compSet (g t).1) :=
    Set.disjoint_iUnion_right.mpr fun t ↦ compSet_disjoint (g t).1
  have hdisj_12 : Disjoint T₁.verts T₂.verts := by
    rw [hverts₁, hverts₂]
    exact Disjoint.union_left hdisj_T_g (hdisj_f1_g.mono_left Set.sdiff_subset)
  have hy_br_T₁ : y_br ∈ T₁.verts := hbip₁.right_subset_verts hy_br
  have hx_br_XT₂ : x_br ∈ ⋃ t, (B (g t)).1 := Set.mem_iUnion.mpr ⟨0, hx_br⟩
  have hx_br_T₂ : x_br ∈ T₂.verts := hbip₂.left_subset_verts hx_br_XT₂
  let J := bridgeJoin T₁ T₂ hy_br_T₁ hx_br_T₂ hadj_br
  have hJ_tree : J.coe.IsTree :=
    isTree_coe_bridgeJoin hdisj_12 hy_br_T₁ hx_br_T₂ hadj_br hTree₁ hTree₂
  have hJ_bip : IsBipartiteOn J ((X₀ ∪ ⋃ i, (B (f₁ i)).1) ∪ ⋃ t, (B (g t)).1)
      ((Y₀ ∪ ((⋃ i, (B (f₁ i)).2) \ {y_p})) ∪ ⋃ t, (B (g t)).2) :=
    isBipartiteOn_bridgeJoin hdisj_12 hy_br_T₁ hx_br_T₂ hadj_br hbip₁ hbip₂
      (.inr ⟨hy_br, hx_br_XT₂⟩)
  have hy_q_YT₂ : y_q ∈ ⋃ t, (B (g t)).2 := Set.mem_iUnion.mpr ⟨Fin.last k, hy_q_last⟩
  have hy_q_YJ : y_q ∈ (Y₀ ∪ ((⋃ i, (B (f₁ i)).2) \ {y_p})) ∪ ⋃ t, (B (g t)).2 := .inr hy_q_YT₂
  have hy_q_J : y_q ∈ J.verts := hJ_bip.right_subset_verts hy_q_YJ
  have hy_p_in_1 : y_p ∈ ⋃ i, compSet (f₁ i).1 :=
    Set.mem_iUnion.mpr ⟨Fin.last m₁,
      (hB (f₁ (Fin.last m₁))).1 ▸ .inr (hchain₁.2.1.symm ▸ hy_p)⟩
  have hy_p_not_T : y_p ∉ T.verts :=
    Set.disjoint_right.mp (Set.disjoint_iUnion_right.mpr fun i ↦ compSet_disjoint (f₁ i).1)
      hy_p_in_1
  have hy_p_not_2 : y_p ∉ ⋃ t, compSet (g t).1 := Set.disjoint_left.mp hdisj_f1_g hy_p_in_1
  have hy_p_not_J : y_p ∉ J.verts := by
    rw [bridgeJoin_verts, hverts₁, hverts₂]
    rintro ((hT | h1) | h2); exacts [hy_p_not_T hT, h1.2 rfl, hy_p_not_2 h2]
  have hy_q_ne_xbr : y_q ≠ x_br := fun h ↦
    Set.disjoint_left.mp hbip₂.disjoint (h ▸ hx_br_XT₂) hy_q_YT₂
  have hy_q_J_deg : (J.neighborSet y_q).ncard = 1 := by
    rw [ncard_neighborSet_bridgeJoin_of_mem_right hdisj_12 hy_br_T₁ hx_br_T₂ hadj_br
      (hbip₂.right_subset_verts hy_q_YT₂) hy_q_ne_xbr, hy_q_deg1]
  have hYJ_other_deg : ∀ y ∈ ((Y₀ ∪ ((⋃ i, (B (f₁ i)).2) \ {y_p})) ∪ ⋃ t, (B (g t)).2) \ {y_q},
      2 ≤ (J.neighborSet y).ncard := by
    rintro y ⟨hy₁ | hy₂, hy_ne_yq⟩
    · by_cases hy_eq_br : y = y_br
      · subst hy_eq_br
        rw [ncard_neighborSet_bridgeJoin_fst hdisj_12 hy_br_T₁ hx_br_T₂ hadj_br (Set.toFinite _)]
        have h2 := hY₁_deg y hy₁; omega
      · rw [ncard_neighborSet_bridgeJoin_of_mem_left hdisj_12 hy_br_T₁ hx_br_T₂ hadj_br
          (hbip₁.right_subset_verts hy₁) hy_eq_br]
        exact hY₁_deg y hy₁
    · have hy_ne_xbr : y ≠ x_br := fun h ↦
        Set.disjoint_left.mp hbip₂.disjoint (h ▸ hx_br_XT₂) hy₂
      rw [ncard_neighborSet_bridgeJoin_of_mem_right hdisj_12 hy_br_T₁ hx_br_T₂ hadj_br
        (hbip₂.right_subset_verts hy₂) hy_ne_xbr]
      exact hY₂_deg y ⟨hy₂, hy_ne_yq⟩
  let T' := attachLeaf J hy_q_J hy_p_not_J hadj_qp
  have heven : IsEvenTree T'.coe :=
    isEvenTree_coe_attachLeaf hy_q_J hy_p_not_J hadj_qp hJ_tree hJ_bip hy_q_YJ
      (by omega) hYJ_other_deg
  let S_comps : Set F.ConnectedComponent :=
    (Set.range fun i ↦ (f₁ i).1) ∪ (Set.range fun t ↦ (g t).1)
  have hT'_verts : T'.verts = T.verts ∪ ⋃ C ∈ S_comps, compSet C := by
    rw [attachLeaf_verts, bridgeJoin_verts, hverts₁, hverts₂]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_iUnion, S_comps, Set.mem_range]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with hzp | (hT | ⟨⟨i, hi⟩, _⟩) | ⟨t, ht⟩
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hzp.symm ▸ hy_p_in_1)
        exact .inr ⟨(f₁ i).1, .inl ⟨i, rfl⟩, hi⟩
      · exact .inl hT
      · exact .inr ⟨(f₁ i).1, .inl ⟨i, rfl⟩, hi⟩
      · exact .inr ⟨(g t).1, .inr ⟨t, rfl⟩, ht⟩
    · by_cases hzp : z = y_p
      · exact .inl hzp
      · refine .inr ?_
        rcases h with hT | ⟨_, (⟨i, rfl⟩ | ⟨t, rfl⟩), hmem⟩
        exacts [.inl (.inl hT), .inl (.inr ⟨⟨i, hmem⟩, hzp⟩), .inr ⟨t, hmem⟩]
  exact goodEvenTree_contradicts_max hmax hF
    (Set.Nonempty.inl (Set.range_nonempty _)) hT'_verts heven

end AdditiveChainHelpers

end Papers.arxiv_2408_07056
