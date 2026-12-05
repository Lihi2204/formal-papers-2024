module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Zhipeng Gao, Xiangzhou Liu,
   and Jun Yue, "A short note on spanning even trees", arXiv:2408.07056 (v1),
   https://arxiv.org/abs/2408.07056v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2408_07056.Defs

/-!
# Subgraph Bipartitions, Bridge Gluing, and Pendant-Leaf Attachment

This module develops under standard Lean axioms the subgraph-bipartition, bridge-gluing,
leaf-attachment, and leaf-deletion infrastructure used throughout the Section 2 tree surgeries of
`arXiv:2408.07056v1`:

1. **Subgraph bipartitions (`IsBipartiteOn`) and even-tree criteria**: ambient-vertex bipartitions
   `(X, Y)` of `T : G.Subgraph`, neighbor-set cardinality bridges between `T.coe` and `T`,
   sufficient degree-bound criteria for `IsEvenTree T.coe`, and canonical extraction of a
   leaf-containing bipartition `(X₀, Y₀)` with `∀ y ∈ Y₀, 2 ≤ (T.neighborSet y).ncard` on finite
   vertex types.
2. **Bridge gluing (`bridgeJoin`), pendant-leaf attachment (`attachLeaf`), and leaf deletion
   (`deleteVerts_singleton_of_leaf`)**: joining vertex-disjoint subtrees across an ambient edge,
   attaching a pendant leaf to a vertex of `Y`, and deleting a degree-`1` vertex of `Y`, while
   tracking tree structure, exact neighbor sets, neighbor-set `ncard` values, and bipartitions.

## Main declarations

- `Papers.arxiv_2408_07056.IsBipartiteOn`,
  `Papers.arxiv_2408_07056.isEvenTree_coe_of_isBipartiteOn`,
  `Papers.arxiv_2408_07056.exists_isBipartiteOn_leaf_subset_of_isEvenTree`,
  `Papers.arxiv_2408_07056.exists_isBipartiteOn_of_isEvenTree`
- `Papers.arxiv_2408_07056.bridgeJoin`, `Papers.arxiv_2408_07056.isTree_coe_bridgeJoin`,
  `Papers.arxiv_2408_07056.isBipartiteOn_bridgeJoin`
- `Papers.arxiv_2408_07056.attachLeaf`, `Papers.arxiv_2408_07056.isTree_coe_attachLeaf`,
  `Papers.arxiv_2408_07056.isBipartiteOn_attachLeaf`,
  `Papers.arxiv_2408_07056.isEvenTree_coe_attachLeaf`
- `Papers.arxiv_2408_07056.deleteVerts_singleton_of_leaf`

## Source correspondence

Supports the subtree-gluing and pendant-chord constructions in Section 2 of `arXiv:2408.07056v1`
(`main.tex`, lines 195–313, used in ,
, and `\label{X_{0}}`).
-/

public section

open SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2408_07056

/-! ### 1. Subgraph Bipartitions and Even-Tree Criteria -/

section SubgraphBipartition

variable {V : Type*}

/-- A subgraph `T : G.Subgraph` has bipartition `(X, Y)` on its vertex set if `X ∪ Y = T.verts`,
`Disjoint X Y`, and every edge of `T` crosses between `X` and `Y`. -/
def IsBipartiteOn {G : SimpleGraph V} (T : G.Subgraph) (X Y : Set V) : Prop :=
  X ∪ Y = T.verts ∧ Disjoint X Y ∧
    ∀ ⦃u v : V⦄, T.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)

/-- Definitional expansion of `IsBipartiteOn`. -/
theorem isBipartiteOn_def {G : SimpleGraph V} (T : G.Subgraph) (X Y : Set V) :
    IsBipartiteOn T X Y =
      (X ∪ Y = T.verts ∧ Disjoint X Y ∧
        ∀ ⦃u v : V⦄, T.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) := by rfl

@[simp, grind =]
theorem isBipartiteOn_iff {G : SimpleGraph V} {T : G.Subgraph} {X Y : Set V} :
    IsBipartiteOn T X Y ↔
      X ∪ Y = T.verts ∧ Disjoint X Y ∧
        ∀ ⦃u v : V⦄, T.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X) := by rfl

/-- Vertex-cover equality `X ∪ Y = T.verts` for `IsBipartiteOn T X Y`. -/
theorem IsBipartiteOn.union_eq {G : SimpleGraph V} {T : G.Subgraph} {X Y : Set V}
    (h : IsBipartiteOn T X Y) : X ∪ Y = T.verts := h.1

/-- Disjointness of `X` and `Y` for `IsBipartiteOn T X Y`. -/
theorem IsBipartiteOn.disjoint {G : SimpleGraph V} {T : G.Subgraph} {X Y : Set V}
    (h : IsBipartiteOn T X Y) : Disjoint X Y := h.2.1

/-- Edge-crossing property of `IsBipartiteOn T X Y`. -/
theorem IsBipartiteOn.mem_of_adj {G : SimpleGraph V} {T : G.Subgraph} {X Y : Set V}
    (h : IsBipartiteOn T X Y) {u v : V} (hadj : T.Adj u v) :
    (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X) := h.2.2 hadj

/-- The left part `X` of `IsBipartiteOn T X Y` is contained in `T.verts`. -/
theorem IsBipartiteOn.left_subset_verts {G : SimpleGraph V} {T : G.Subgraph} {X Y : Set V}
    (h : IsBipartiteOn T X Y) : X ⊆ T.verts :=
  h.union_eq ▸ Set.subset_union_left

/-- The right part `Y` of `IsBipartiteOn T X Y` is contained in `T.verts`. -/
theorem IsBipartiteOn.right_subset_verts {G : SimpleGraph V} {T : G.Subgraph} {X Y : Set V}
    (h : IsBipartiteOn T X Y) : Y ⊆ T.verts :=
  h.union_eq ▸ Set.subset_union_right

/-- Symmetry of `IsBipartiteOn`. -/
theorem IsBipartiteOn.symm {G : SimpleGraph V} {T : G.Subgraph} {X Y : Set V}
    (h : IsBipartiteOn T X Y) : IsBipartiteOn T Y X :=
  ⟨Set.union_comm X Y ▸ h.union_eq, h.disjoint.symm, fun _ _ hadj ↦ (h.mem_of_adj hadj).symm⟩

/-- Bridge from `IsBipartiteOn T X Y` to `T.coe.IsBipartiteWith` on `T.verts`. -/
theorem IsBipartiteOn.isBipartiteWith_coe {G : SimpleGraph V} {T : G.Subgraph}
    {X Y : Set V} (h : IsBipartiteOn T X Y) :
    T.coe.IsBipartiteWith {x : T.verts | x.1 ∈ X} {y : T.verts | y.1 ∈ Y} where
  disjoint := Set.disjoint_left.mpr fun _ hxX hxY ↦ Set.disjoint_left.mp h.disjoint hxX hxY
  mem_of_adj _ _ hadj := h.mem_of_adj hadj

/-- For `v ∈ T.verts`, the neighbor-set `ncard` of `⟨v, hv⟩` in `T.coe` equals
`(T.neighborSet v).ncard`. -/
theorem ncard_coe_neighborSet {G : SimpleGraph V} (T : G.Subgraph) {v : V}
    (hv : v ∈ T.verts) :
    (T.coe.neighborSet ⟨v, hv⟩).ncard = (T.neighborSet v).ncard := by
  have himg : Subtype.val '' (T.coe.neighborSet ⟨v, hv⟩) = T.neighborSet v := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Subgraph.coe_adj, Subtype.exists,
      exists_and_right, exists_eq_right, Subgraph.mem_neighborSet]
    exact ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨T.edge_vert hadj.symm, hadj⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- If `T.coe` is a tree with `IsBipartiteOn T X Y` and no vertex of `Y` has neighbor-set `ncard`
equal to `1` in `T`, then `T.coe` is an even tree. -/
theorem isEvenTree_coe_of_isBipartiteOn_ncard_ne_one {G : SimpleGraph V} {T : G.Subgraph}
    {X Y : Set V} (hTree : T.coe.IsTree) (hbip : IsBipartiteOn T X Y)
    (hY : ∀ y ∈ Y, (T.neighborSet y).ncard ≠ 1) :
    IsEvenTree T.coe := by
  refine isEvenTree_of_isBipartiteWith_ncard_ne_one hTree ?_ hbip.isBipartiteWith_coe ?_
  · ext x
    have hx : x.1 ∈ X ∪ Y := hbip.union_eq.symm ▸ x.2
    simpa using hx
  · rintro ⟨y, hyT⟩ hyY
    rw [ncard_coe_neighborSet T hyT]
    exact hY y hyY

/-- If `T.coe` is a tree with `IsBipartiteOn T X Y` and every vertex of `Y` has neighbor-set
`ncard` at least `2` in `T`, then `T.coe` is an even tree. -/
theorem isEvenTree_coe_of_isBipartiteOn {G : SimpleGraph V} {T : G.Subgraph}
    {X Y : Set V} (hTree : T.coe.IsTree) (hbip : IsBipartiteOn T X Y)
    (hY : ∀ y ∈ Y, 2 ≤ (T.neighborSet y).ncard) :
    IsEvenTree T.coe :=
  isEvenTree_coe_of_isBipartiteOn_ncard_ne_one hTree hbip fun y hy h1 ↦ by
    have h2 := hY y hy
    omega

/-- Canonical bipartition extraction for an even tree subgraph `T : G.Subgraph` without
finiteness: there exist `X₀, Y₀` with `IsBipartiteOn T X₀ Y₀` such that `X₀` contains every vertex
of `T` with neighbor-set `ncard` equal to `1` and every `y ∈ Y₀` has nonempty neighbor set. -/
theorem exists_isBipartiteOn_leaf_subset_of_isEvenTree {G : SimpleGraph V}
    {T : G.Subgraph} (hT : IsEvenTree T.coe) :
    ∃ X₀ Y₀ : Set V, IsBipartiteOn T X₀ Y₀ ∧
      (∀ u ∈ T.verts, (T.neighborSet u).ncard = 1 → u ∈ X₀) ∧
      (∀ y ∈ Y₀, (T.neighborSet y).Nonempty) := by
  classical
  let u₀ : T.verts :=
    if hex : ∃ u : T.verts, (T.coe.neighborSet u).ncard = 1 then hex.choose
    else hT.isTree.connected.nonempty.some
  let X₀ : Set V := {v | ∃ hv : v ∈ T.verts, Even (T.coe.dist u₀ ⟨v, hv⟩)}
  let Y₀ : Set V := {v | ∃ hv : v ∈ T.verts, Odd (T.coe.dist u₀ ⟨v, hv⟩)}
  refine ⟨X₀, Y₀, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · ext v
    simp only [Set.mem_union, X₀, Y₀, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ h.elim (fun ⟨hv, _⟩ ↦ hv) (fun ⟨hv, _⟩ ↦ hv), fun hv ↦ ?_⟩
    rcases Nat.even_or_odd (T.coe.dist u₀ ⟨v, hv⟩) with he | ho
    exacts [.inl ⟨hv, he⟩, .inr ⟨hv, ho⟩]
  · exact Set.disjoint_left.mpr fun _ ⟨_, he⟩ ⟨_, ho⟩ ↦ (Nat.not_odd_iff_even.mpr he) ho
  · intro a b hadj
    have ha : a ∈ T.verts := T.edge_vert hadj
    have hb : b ∈ T.verts := T.edge_vert hadj.symm
    have hadj_coe : T.coe.Adj ⟨a, ha⟩ ⟨b, hb⟩ := hadj
    simp only [X₀, Y₀, Set.mem_ofPred_eq]
    rcases hT.isTree.dist_eq_dist_add_one_of_adj u₀ hadj_coe with hab | hba
    · rcases Nat.even_or_odd (T.coe.dist u₀ ⟨b, hb⟩) with hbE | hbO
      exacts [.inr ⟨⟨ha, hab ▸ hbE.add_one⟩, ⟨hb, hbE⟩⟩,
        .inl ⟨⟨ha, hab ▸ hbO.add_one⟩, ⟨hb, hbO⟩⟩]
    · rcases Nat.even_or_odd (T.coe.dist u₀ ⟨a, ha⟩) with haE | haO
      exacts [.inl ⟨⟨ha, haE⟩, ⟨hb, hba ▸ haE.add_one⟩⟩,
        .inr ⟨⟨ha, haO⟩, ⟨hb, hba ▸ haO.add_one⟩⟩]
  · intro u hu hdeg
    have hdeg_coe : (T.coe.neighborSet ⟨u, hu⟩).ncard = 1 :=
      (ncard_coe_neighborSet T hu).trans hdeg
    have hex : ∃ w : T.verts, (T.coe.neighborSet w).ncard = 1 := ⟨⟨u, hu⟩, hdeg_coe⟩
    have hu₀ : (T.coe.neighborSet u₀).ncard = 1 := by
      simp only [u₀, hex, ↓reduceDIte]
      exact hex.choose_spec
    exact ⟨hu, hT.even_dist hu₀ hdeg_coe⟩
  · rintro y ⟨hy, hodd⟩
    have hne : (⟨y, hy⟩ : T.verts) ≠ u₀ := fun heq ↦ by
      rw [heq, dist_self] at hodd
      exact Nat.not_odd_zero hodd
    obtain ⟨p⟩ := hT.isTree.connected ⟨y, hy⟩ u₀
    exact ⟨(p.snd : V), p.adj_snd (Walk.not_nil_of_ne hne)⟩

/-- Canonical bipartition extraction for a finite even tree subgraph `T : G.Subgraph`: there exist
`X₀, Y₀` with `IsBipartiteOn T X₀ Y₀` such that `X₀` contains every vertex of `T` with
neighbor-set `ncard` equal to `1` and every vertex of `Y₀` has `ncard` at least `2` in `T`. -/
theorem exists_isBipartiteOn_of_isEvenTree [Finite V] {G : SimpleGraph V}
    {T : G.Subgraph} (hT : IsEvenTree T.coe) :
    ∃ X₀ Y₀ : Set V, IsBipartiteOn T X₀ Y₀ ∧
      (∀ u ∈ T.verts, (T.neighborSet u).ncard = 1 → u ∈ X₀) ∧
      (∀ y ∈ Y₀, 2 ≤ (T.neighborSet y).ncard) := by
  obtain ⟨X₀, Y₀, hbip, hleaves, hnonempty⟩ :=
    exists_isBipartiteOn_leaf_subset_of_isEvenTree hT
  refine ⟨X₀, Y₀, hbip, hleaves, fun y hy ↦ ?_⟩
  have hpos : 0 < (T.neighborSet y).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (hnonempty y hy)
  have hne1 : (T.neighborSet y).ncard ≠ 1 := fun h1 ↦
    Set.disjoint_left.mp hbip.disjoint (hleaves y (hbip.right_subset_verts hy) h1) hy
  omega

end SubgraphBipartition

/-! ### 2. Subtree Bridge Gluing (`bridgeJoin`) and Pendant-Leaf Attachment (`attachLeaf`) -/

section BridgeJoinAndAttachLeaf

variable {V : Type*}

/-- Join two subgraphs `T₁, T₂ : G.Subgraph` by adding a single ambient edge `G.Adj u v` between
`u ∈ T₁.verts` and `v ∈ T₂.verts`. -/
def bridgeJoin {G : SimpleGraph V} (T₁ T₂ : G.Subgraph) {u v : V}
    (hu : u ∈ T₁.verts) (hv : v ∈ T₂.verts) (hadj : G.Adj u v) : G.Subgraph where
  verts := T₁.verts ∪ T₂.verts
  Adj a b := T₁.Adj a b ∨ T₂.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  adj_sub h := by
    rcases h with h1 | h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [T₁.adj_sub h1, T₂.adj_sub h2, hadj, hadj.symm]
  edge_vert h := by
    rcases h with h1 | h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl (T₁.edge_vert h1), .inr (T₂.edge_vert h2), .inl hu, .inr hv]
  symm.symm _ _ h := by
    rcases h with h1 | h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl h1.symm, .inr (.inl h2.symm), .inr (.inr (.inr ⟨rfl, rfl⟩)),
      .inr (.inr (.inl ⟨rfl, rfl⟩))]

@[simp, grind =]
theorem bridgeJoin_verts {G : SimpleGraph V} (T₁ T₂ : G.Subgraph) {u v : V}
    (hu : u ∈ T₁.verts) (hv : v ∈ T₂.verts) (hadj : G.Adj u v) :
    (bridgeJoin T₁ T₂ hu hv hadj).verts = T₁.verts ∪ T₂.verts := by rfl

@[simp, grind =]
theorem bridgeJoin_adj {G : SimpleGraph V} (T₁ T₂ : G.Subgraph) {u v a b : V}
    (hu : u ∈ T₁.verts) (hv : v ∈ T₂.verts) (hadj : G.Adj u v) :
    (bridgeJoin T₁ T₂ hu hv hadj).Adj a b ↔
      T₁.Adj a b ∨ T₂.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by rfl

private lemma isCycle_of_map_injective {α β : Type*} {H₁ : SimpleGraph α} {H₂ : SimpleGraph β}
    {f : H₁ →g H₂} (_hinj : Function.Injective f) {x : α} {q : H₁.Walk x x}
    (hc : (q.map f).IsCycle) : q.IsCycle := by
  rw [Walk.isCycle_def] at hc ⊢
  refine ⟨⟨?_⟩, fun hnil ↦ hc.2.1 (by simp [hnil]), ?_⟩
  · have hedges : (q.map f).edges = q.edges.map (Sym2.map f) := Walk.edges_map f q
    exact (hedges ▸ hc.1.edges_nodup).of_map _
  · have hsupp : (q.map f).support.tail = q.support.tail.map f := by
      rw [Walk.support_map]
      cases q.support <;> rfl
    exact (hsupp ▸ hc.2.2).of_map _

private lemma lift_walk_sup_left {G : SimpleGraph V} {T₁ T₂ : G.Subgraph}
    (hdisj : Disjoint T₁.verts T₂.verts) {x y : (T₁ ⊔ T₂).verts}
    (p : (T₁ ⊔ T₂).coe.Walk x y) (hx : x.1 ∈ T₁.verts) :
    ∃ (hy : y.1 ∈ T₁.verts) (q : T₁.coe.Walk ⟨x.1, hx⟩ ⟨y.1, hy⟩),
      q.map (Subgraph.inclusion le_sup_left) = p := by
  induction p with
  | nil => exact ⟨hx, .nil, rfl⟩
  | @cons a b c hadj p' ih =>
    rcases hadj with h1 | h2
    · have hb : b.1 ∈ T₁.verts := T₁.edge_vert h1.symm
      obtain ⟨hc, q', hq'⟩ := ih hb
      let h1' : T₁.coe.Adj ⟨a.1, hx⟩ ⟨b.1, hb⟩ := h1
      refine ⟨hc, .cons h1' q', ?_⟩
      rw [Walk.map_cons, hq']
      rfl
    · exact (Set.disjoint_left.mp hdisj hx (T₂.edge_vert h2)).elim

private lemma isAcyclic_coe_sup_of_disjoint {G : SimpleGraph V} {T₁ T₂ : G.Subgraph}
    (hdisj : Disjoint T₁.verts T₂.verts) (h₁ : T₁.coe.IsAcyclic) (h₂ : T₂.coe.IsAcyclic) :
    (T₁ ⊔ T₂).coe.IsAcyclic := by
  intro w c hc
  rcases w.2 with hw₁ | hw₂
  · obtain ⟨_, q, hq⟩ := lift_walk_sup_left hdisj c hw₁
    exact h₁ q (isCycle_of_map_injective (Subgraph.inclusion.injective le_sup_left) (hq ▸ hc))
  · let e : (T₁ ⊔ T₂).coe ≃g (T₂ ⊔ T₁).coe :=
      { toFun := fun x ↦ ⟨x.1, x.2.symm⟩
        invFun := fun x ↦ ⟨x.1, x.2.symm⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := or_comm }
    have hc' : (c.map e.toHom).IsCycle := hc.map e.injective
    obtain ⟨_, q, hq⟩ := lift_walk_sup_left hdisj.symm (c.map e.toHom) hw₂
    exact h₂ q (isCycle_of_map_injective (Subgraph.inclusion.injective le_sup_left) (hq ▸ hc'))

/-- Joining two vertex-disjoint subtrees `T₁` and `T₂` across a single ambient edge produces a
tree. -/
theorem isTree_coe_bridgeJoin {G : SimpleGraph V} {T₁ T₂ : G.Subgraph} {u v : V}
    (hdisj : Disjoint T₁.verts T₂.verts) (hu : u ∈ T₁.verts) (hv : v ∈ T₂.verts)
    (hadj : G.Adj u v) (hT₁ : T₁.coe.IsTree) (hT₂ : T₂.coe.IsTree) :
    (bridgeJoin T₁ T₂ hu hv hadj).coe.IsTree := by
  let J := bridgeJoin T₁ T₂ hu hv hadj
  let u' : (T₁ ⊔ T₂).verts := ⟨u, .inl hu⟩
  let v' : (T₁ ⊔ T₂).verts := ⟨v, .inr hv⟩
  have hJv : J.verts = (T₁ ⊔ T₂).verts :=
    (bridgeJoin_verts T₁ T₂ hu hv hadj).trans (Subgraph.verts_sup T₁ T₂).symm
  let eJ : J.coe ≃g (T₁ ⊔ T₂).coe ⊔ SimpleGraph.edge u' v' :=
    { toFun := fun x ↦ ⟨x.1, Eq.mp (congrArg (x.1 ∈ ·) hJv) x.2⟩
      invFun := fun x ↦ ⟨x.1, Eq.mp (congrArg (x.1 ∈ ·) hJv.symm) x.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := by
        intro a b
        change ((T₁ ⊔ T₂).coe ⊔ SimpleGraph.edge u' v').Adj ⟨a.1, _⟩ ⟨b.1, _⟩ ↔ J.coe.Adj a b
        simp only [SimpleGraph.sup_adj, Subgraph.coe_adj, Subgraph.sup_adj, edge_adj,
          J, bridgeJoin_adj, Subtype.ext_iff, u', v']
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with (h1 | h2) | ⟨(⟨ha, hb⟩ | ⟨ha, hb⟩), _⟩
          exacts [.inl h1, .inr (.inl h2), .inr (.inr (.inl ⟨ha, hb⟩)),
            .inr (.inr (.inr ⟨ha, hb⟩))]
        · rcases h with h1 | h2 | ⟨ha, hb⟩ | ⟨ha, hb⟩
          exacts [.inl (.inl h1), .inl (.inr h2),
            .inr ⟨.inl ⟨ha, hb⟩,
              fun heq ↦ hadj.ne (ha.symm.trans ((congrArg Subtype.val heq).trans hb))⟩,
            .inr ⟨.inr ⟨ha, hb⟩,
              fun heq ↦ hadj.ne.symm (ha.symm.trans ((congrArg Subtype.val heq).trans hb))⟩] }
  have hnreach : ¬ (T₁ ⊔ T₂).coe.Reachable u' v' := by
    rintro ⟨p⟩
    obtain ⟨hv₁, _, _⟩ := lift_walk_sup_left hdisj p hu
    exact Set.disjoint_left.mp hdisj hv₁ hv
  have hacyc : J.coe.IsAcyclic :=
    eJ.isAcyclic_iff.mpr
      ((isAcyclic_coe_sup_of_disjoint hdisj hT₁.isAcyclic hT₂.isAcyclic).sup_edge_of_not_reachable
        hnreach)
  have hle₁ : T₁ ≤ J := ⟨Set.subset_union_left, fun _ _ h ↦ Or.inl h⟩
  have hle₂ : T₂ ≤ J := ⟨Set.subset_union_right, fun _ _ h ↦ Or.inr (Or.inl h)⟩
  have huv_J : J.coe.Adj ⟨u, .inl hu⟩ ⟨v, .inr hv⟩ := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hreach_u : ∀ x : J.verts, J.coe.Reachable x ⟨u, .inl hu⟩ := fun x ↦ by
    rcases x.2 with hx₁ | hx₂
    · exact (hT₁.connected ⟨x.1, hx₁⟩ ⟨u, hu⟩).map (Subgraph.inclusion hle₁)
    · exact ((hT₂.connected ⟨x.1, hx₂⟩ ⟨v, hv⟩).map (Subgraph.inclusion hle₂)).trans
        huv_J.symm.reachable
  have : Nonempty J.verts := ⟨⟨u, .inl hu⟩⟩
  exact ⟨⟨fun x y ↦ (hreach_u x).trans (hreach_u y).symm⟩, hacyc⟩

/-- Neighbor set at the left bridge endpoint `u` in `bridgeJoin`. -/
theorem neighborSet_bridgeJoin_fst {G : SimpleGraph V} {T₁ T₂ : G.Subgraph} {u v : V}
    (hdisj : Disjoint T₁.verts T₂.verts) (hu : u ∈ T₁.verts) (hv : v ∈ T₂.verts)
    (hadj : G.Adj u v) :
    (bridgeJoin T₁ T₂ hu hv hadj).neighborSet u = insert v (T₁.neighborSet u) := by
  ext w
  have hu_not_T₂ : u ∉ T₂.verts := Set.disjoint_left.mp hdisj hu
  rw [Subgraph.mem_neighborSet, bridgeJoin_adj, Set.mem_insert_iff, Subgraph.mem_neighborSet]
  exact ⟨fun h ↦ h.elim .inr fun h' ↦ h'.elim (fun h2 ↦ (hu_not_T₂ (T₂.edge_vert h2)).elim)
    fun h'' ↦ h''.elim (fun ⟨_, hw⟩ ↦ .inl hw) (fun ⟨huv, _⟩ ↦ (hadj.ne huv).elim),
    fun h ↦ h.elim (fun hw ↦ .inr (.inr (.inl ⟨rfl, hw⟩))) .inl⟩

/-- Neighbor set at the right bridge endpoint `v` in `bridgeJoin`. -/
theorem neighborSet_bridgeJoin_snd {G : SimpleGraph V} {T₁ T₂ : G.Subgraph} {u v : V}
    (hdisj : Disjoint T₁.verts T₂.verts) (hu : u ∈ T₁.verts) (hv : v ∈ T₂.verts)
    (hadj : G.Adj u v) :
    (bridgeJoin T₁ T₂ hu hv hadj).neighborSet v = insert u (T₂.neighborSet v) := by
  ext w
  have hv_not_T₁ : v ∉ T₁.verts := Set.disjoint_right.mp hdisj hv
  rw [Subgraph.mem_neighborSet, bridgeJoin_adj, Set.mem_insert_iff, Subgraph.mem_neighborSet]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ (hv_not_T₁ (T₁.edge_vert h1)).elim) fun h' ↦
    h'.elim .inr fun h'' ↦ h''.elim (fun ⟨hvu, _⟩ ↦ (hadj.ne.symm hvu).elim)
      (fun ⟨_, hw⟩ ↦ .inl hw),
    fun h ↦ h.elim (fun hw ↦ .inr (.inr (.inr ⟨rfl, hw⟩))) (fun h2 ↦ .inr (.inl h2))⟩

/-- Neighbor set of any vertex `x ∈ T₁.verts` with `x ≠ u` is unchanged in `bridgeJoin`. -/
theorem neighborSet_bridgeJoin_of_mem_left {G : SimpleGraph V} {T₁ T₂ : G.Subgraph}
    {u v x : V} (hdisj : Disjoint T₁.verts T₂.verts) (hu : u ∈ T₁.verts) (hv : v ∈ T₂.verts)
    (hadj : G.Adj u v) (hx : x ∈ T₁.verts) (hxu : x ≠ u) :
    (bridgeJoin T₁ T₂ hu hv hadj).neighborSet x = T₁.neighborSet x := by
  ext w
  have hx_not_T₂ : x ∉ T₂.verts := Set.disjoint_left.mp hdisj hx
  have hxv : x ≠ v := fun h ↦ hx_not_T₂ (h ▸ hv)
  simp only [Subgraph.mem_neighborSet, bridgeJoin_adj]
  exact ⟨fun h ↦ h.elim id fun h' ↦ h'.elim (fun h2 ↦ (hx_not_T₂ (T₂.edge_vert h2)).elim)
    fun h'' ↦ h''.elim (fun ⟨h1, _⟩ ↦ (hxu h1).elim) (fun ⟨h2, _⟩ ↦ (hxv h2).elim), .inl⟩

/-- Neighbor set of any vertex `y ∈ T₂.verts` with `y ≠ v` is unchanged in `bridgeJoin`. -/
theorem neighborSet_bridgeJoin_of_mem_right {G : SimpleGraph V} {T₁ T₂ : G.Subgraph}
    {u v y : V} (hdisj : Disjoint T₁.verts T₂.verts) (hu : u ∈ T₁.verts) (hv : v ∈ T₂.verts)
    (hadj : G.Adj u v) (hy : y ∈ T₂.verts) (hyv : y ≠ v) :
    (bridgeJoin T₁ T₂ hu hv hadj).neighborSet y = T₂.neighborSet y := by
  ext w
  have hy_not_T₁ : y ∉ T₁.verts := Set.disjoint_right.mp hdisj hy
  have hyu : y ≠ u := fun h ↦ hy_not_T₁ (h ▸ hu)
  simp only [Subgraph.mem_neighborSet, bridgeJoin_adj]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ (hy_not_T₁ (T₁.edge_vert h1)).elim) fun h' ↦
    h'.elim id fun h'' ↦ h''.elim (fun ⟨h1, _⟩ ↦ (hyu h1).elim) (fun ⟨h2, _⟩ ↦ (hyv h2).elim),
    fun h ↦ .inr (.inl h)⟩

/-- Neighbor-set `ncard` at `u` increases by `1` under `bridgeJoin`. -/
theorem ncard_neighborSet_bridgeJoin_fst {G : SimpleGraph V} {T₁ T₂ : G.Subgraph}
    {u v : V} (hdisj : Disjoint T₁.verts T₂.verts) (hu : u ∈ T₁.verts) (hv : v ∈ T₂.verts)
    (hadj : G.Adj u v) (hfin : (T₁.neighborSet u).Finite) :
    ((bridgeJoin T₁ T₂ hu hv hadj).neighborSet u).ncard =
      (T₁.neighborSet u).ncard + 1 := by
  have hv_not : v ∉ T₁.neighborSet u := fun h ↦
    Set.disjoint_right.mp hdisj hv (T₁.neighborSet_subset_verts u h)
  rw [neighborSet_bridgeJoin_fst hdisj hu hv hadj, Set.ncard_insert_of_notMem hv_not hfin]

/-- Neighbor-set `ncard` at `v` increases by `1` under `bridgeJoin`. -/
theorem ncard_neighborSet_bridgeJoin_snd {G : SimpleGraph V} {T₁ T₂ : G.Subgraph}
    {u v : V} (hdisj : Disjoint T₁.verts T₂.verts) (hu : u ∈ T₁.verts) (hv : v ∈ T₂.verts)
    (hadj : G.Adj u v) (hfin : (T₂.neighborSet v).Finite) :
    ((bridgeJoin T₁ T₂ hu hv hadj).neighborSet v).ncard =
      (T₂.neighborSet v).ncard + 1 := by
  have hu_not : u ∉ T₂.neighborSet v := fun h ↦
    Set.disjoint_left.mp hdisj hu (T₂.neighborSet_subset_verts v h)
  rw [neighborSet_bridgeJoin_snd hdisj hu hv hadj, Set.ncard_insert_of_notMem hu_not hfin]

/-- Neighbor-set `ncard` at `x ∈ T₁.verts` (`x ≠ u`) is unchanged under `bridgeJoin`. -/
theorem ncard_neighborSet_bridgeJoin_of_mem_left {G : SimpleGraph V} {T₁ T₂ : G.Subgraph}
    {u v x : V} (hdisj : Disjoint T₁.verts T₂.verts) (hu : u ∈ T₁.verts) (hv : v ∈ T₂.verts)
    (hadj : G.Adj u v) (hx : x ∈ T₁.verts) (hxu : x ≠ u) :
    ((bridgeJoin T₁ T₂ hu hv hadj).neighborSet x).ncard = (T₁.neighborSet x).ncard := by
  rw [neighborSet_bridgeJoin_of_mem_left hdisj hu hv hadj hx hxu]

/-- Neighbor-set `ncard` at `y ∈ T₂.verts` (`y ≠ v`) is unchanged under `bridgeJoin`. -/
theorem ncard_neighborSet_bridgeJoin_of_mem_right {G : SimpleGraph V} {T₁ T₂ : G.Subgraph}
    {u v y : V} (hdisj : Disjoint T₁.verts T₂.verts) (hu : u ∈ T₁.verts) (hv : v ∈ T₂.verts)
    (hadj : G.Adj u v) (hy : y ∈ T₂.verts) (hyv : y ≠ v) :
    ((bridgeJoin T₁ T₂ hu hv hadj).neighborSet y).ncard = (T₂.neighborSet y).ncard := by
  rw [neighborSet_bridgeJoin_of_mem_right hdisj hu hv hadj hy hyv]

/-- Bipartition preservation under `bridgeJoin`: if `IsBipartiteOn T₁ X₁ Y₁` and
`IsBipartiteOn T₂ X₂ Y₂` are vertex-disjoint and `(u, v)` crosses `(X₁ ∪ X₂, Y₁ ∪ Y₂)`, then
`bridgeJoin` has bipartition `(X₁ ∪ X₂, Y₁ ∪ Y₂)`. -/
theorem isBipartiteOn_bridgeJoin {G : SimpleGraph V} {T₁ T₂ : G.Subgraph}
    {X₁ Y₁ X₂ Y₂ : Set V} {u v : V} (hdisj : Disjoint T₁.verts T₂.verts)
    (hu : u ∈ T₁.verts) (hv : v ∈ T₂.verts) (hadj : G.Adj u v)
    (h₁ : IsBipartiteOn T₁ X₁ Y₁) (h₂ : IsBipartiteOn T₂ X₂ Y₂)
    (hcross : (u ∈ X₁ ∧ v ∈ Y₂) ∨ (u ∈ Y₁ ∧ v ∈ X₂)) :
    IsBipartiteOn (bridgeJoin T₁ T₂ hu hv hadj) (X₁ ∪ X₂) (Y₁ ∪ Y₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bridgeJoin_verts, ← h₁.union_eq, ← h₂.union_eq]
    ext x; simp only [Set.mem_union]; tauto
  · exact Disjoint.union_left
      (Disjoint.union_right h₁.disjoint (hdisj.mono h₁.left_subset_verts h₂.right_subset_verts))
      (Disjoint.union_right
        (hdisj.symm.mono h₂.left_subset_verts h₁.right_subset_verts) h₂.disjoint)
  · intro a b hab
    rw [bridgeJoin_adj] at hab
    rcases hab with hab₁ | hab₂ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h₁.mem_of_adj hab₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩
      exacts [.inl ⟨.inl ha, .inl hb⟩, .inr ⟨.inl ha, .inl hb⟩]
    · rcases h₂.mem_of_adj hab₂ with ⟨ha, hb⟩ | ⟨ha, hb⟩
      exacts [.inl ⟨.inr ha, .inr hb⟩, .inr ⟨.inr ha, .inr hb⟩]
    · rcases hcross with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
      exacts [.inl ⟨.inl huX, .inr hvY⟩, .inr ⟨.inl huY, .inr hvX⟩]
    · rcases hcross with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
      exacts [.inr ⟨.inr hvY, .inl huX⟩, .inl ⟨.inr hvX, .inl huY⟩]

/-- Attach a pendant leaf `w ∉ T.verts` to an existing vertex `u ∈ T.verts` via `G.Adj u w`. -/
def attachLeaf {G : SimpleGraph V} (T : G.Subgraph) {u w : V}
    (hu : u ∈ T.verts) (hw : w ∉ T.verts) (hadj : G.Adj u w) : G.Subgraph where
  verts := insert w T.verts
  Adj a b := T.Adj a b ∨ (a = u ∧ b = w) ∨ (a = w ∧ b = u)
  adj_sub h := by
    rcases h with hT | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [T.adj_sub hT, hadj, hadj.symm]
  edge_vert h := by
    rcases h with hT | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Set.mem_insert_of_mem _ (T.edge_vert hT),
      Set.mem_insert_of_mem _ hu, Set.mem_insert _ _]
  symm.symm _ _ h := by
    rcases h with hT | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl hT.symm, .inr (.inr ⟨rfl, rfl⟩), .inr (.inl ⟨rfl, rfl⟩)]

@[simp, grind =]
theorem attachLeaf_verts {G : SimpleGraph V} (T : G.Subgraph) {u w : V}
    (hu : u ∈ T.verts) (hw : w ∉ T.verts) (hadj : G.Adj u w) :
    (attachLeaf T hu hw hadj).verts = insert w T.verts := by rfl

@[simp, grind =]
theorem attachLeaf_adj {G : SimpleGraph V} (T : G.Subgraph) {u w a b : V}
    (hu : u ∈ T.verts) (hw : w ∉ T.verts) (hadj : G.Adj u w) :
    (attachLeaf T hu hw hadj).Adj a b ↔
      T.Adj a b ∨ (a = u ∧ b = w) ∨ (a = w ∧ b = u) := by rfl

private lemma attachLeaf_eq_bridgeJoin {G : SimpleGraph V} (T : G.Subgraph) {u w : V}
    (hu : u ∈ T.verts) (hw : w ∉ T.verts) (hadj : G.Adj u w) :
    attachLeaf T hu hw hadj =
      bridgeJoin T (G.singletonSubgraph w) hu (Set.mem_singleton w) hadj := by
  ext a b
  · simp [bridgeJoin, attachLeaf, or_comm]
  · simp [bridgeJoin, attachLeaf]

/-- Attaching a pendant leaf `w ∉ T.verts` to a tree `T` produces a tree. -/
theorem isTree_coe_attachLeaf {G : SimpleGraph V} {T : G.Subgraph} {u w : V}
    (hu : u ∈ T.verts) (hw : w ∉ T.verts) (hadj : G.Adj u w) (hTree : T.coe.IsTree) :
    (attachLeaf T hu hw hadj).coe.IsTree := by
  rw [attachLeaf_eq_bridgeJoin]
  exact isTree_coe_bridgeJoin (Set.disjoint_singleton_right.mpr hw) hu
    (Set.mem_singleton w) hadj hTree (IsTree.coe_singletonSubgraph G w)

/-- Attaching a pendant leaf `w ∉ T.verts` to `u ∈ Y` places `w` into `insert w X` while keeping
`Y` unchanged. -/
theorem isBipartiteOn_attachLeaf {G : SimpleGraph V} {T : G.Subgraph} {X Y : Set V}
    {u w : V} (hu : u ∈ T.verts) (hw : w ∉ T.verts) (hadj : G.Adj u w)
    (hbip : IsBipartiteOn T X Y) (huY : u ∈ Y) :
    IsBipartiteOn (attachLeaf T hu hw hadj) (insert w X) Y := by
  have hsingle : IsBipartiteOn (G.singletonSubgraph w) {w} ∅ :=
    ⟨Set.union_empty _, Set.disjoint_empty _, fun _ _ h ↦ h.elim⟩
  have h := isBipartiteOn_bridgeJoin (Set.disjoint_singleton_right.mpr hw)
    hu (Set.mem_singleton w) hadj hbip hsingle (.inr ⟨huY, Set.mem_singleton w⟩)
  rwa [← attachLeaf_eq_bridgeJoin, Set.union_singleton, Set.union_empty] at h

/-- Neighbor-set `ncard` at the anchor `u` increases by `1` under `attachLeaf`. -/
theorem ncard_neighborSet_attachLeaf_anchor {G : SimpleGraph V} {T : G.Subgraph}
    {u w : V} (hu : u ∈ T.verts) (hw : w ∉ T.verts) (hadj : G.Adj u w)
    (hfin : (T.neighborSet u).Finite) :
    ((attachLeaf T hu hw hadj).neighborSet u).ncard = (T.neighborSet u).ncard + 1 := by
  rw [attachLeaf_eq_bridgeJoin]
  exact ncard_neighborSet_bridgeJoin_fst (Set.disjoint_singleton_right.mpr hw) hu
    (Set.mem_singleton w) hadj hfin

/-- Neighbor-set `ncard` at the newly attached pendant leaf `w` equals `1`. -/
theorem ncard_neighborSet_attachLeaf_leaf {G : SimpleGraph V} {T : G.Subgraph}
    {u w : V} (hu : u ∈ T.verts) (hw : w ∉ T.verts) (hadj : G.Adj u w) :
    ((attachLeaf T hu hw hadj).neighborSet w).ncard = 1 := by
  rw [attachLeaf_eq_bridgeJoin,
    ncard_neighborSet_bridgeJoin_snd (Set.disjoint_singleton_right.mpr hw) hu
      (Set.mem_singleton w) hadj (by simp)]
  simp

/-- Neighbor-set `ncard` at any vertex `x ∈ T.verts` with `x ≠ u` is unchanged under `attachLeaf`.
-/
theorem ncard_neighborSet_attachLeaf_of_ne {G : SimpleGraph V} {T : G.Subgraph}
    {u w x : V} (hu : u ∈ T.verts) (hw : w ∉ T.verts) (hadj : G.Adj u w)
    (hx : x ∈ T.verts) (hxu : x ≠ u) :
    ((attachLeaf T hu hw hadj).neighborSet x).ncard = (T.neighborSet x).ncard := by
  rw [attachLeaf_eq_bridgeJoin]
  exact ncard_neighborSet_bridgeJoin_of_mem_left (Set.disjoint_singleton_right.mpr hw) hu
    (Set.mem_singleton w) hadj hx hxu

/-- Combined even-tree criterion for `attachLeaf`: if `T.coe` is a tree with
`IsBipartiteOn T X Y`, `u ∈ Y` has `1 ≤ (T.neighborSet u).ncard`, and every `y ∈ Y \ {u}`
satisfies `2 ≤ (T.neighborSet y).ncard`, then attaching leaf `w ∉ T.verts` to `u` yields an even
tree. -/
theorem isEvenTree_coe_attachLeaf [Finite V] {G : SimpleGraph V} {T : G.Subgraph}
    {X Y : Set V} {u w : V} (hu : u ∈ T.verts) (hw : w ∉ T.verts) (hadj : G.Adj u w)
    (hTree : T.coe.IsTree) (hbip : IsBipartiteOn T X Y) (huY : u ∈ Y)
    (hu_deg : 1 ≤ (T.neighborSet u).ncard)
    (hY_deg : ∀ y ∈ Y \ {u}, 2 ≤ (T.neighborSet y).ncard) :
    IsEvenTree (attachLeaf T hu hw hadj).coe := by
  refine isEvenTree_coe_of_isBipartiteOn
    (isTree_coe_attachLeaf hu hw hadj hTree)
    (isBipartiteOn_attachLeaf hu hw hadj hbip huY) fun y hy ↦ ?_
  by_cases hyu : y = u
  · subst hyu
    rw [ncard_neighborSet_attachLeaf_anchor hu hw hadj (Set.toFinite _)]
    omega
  · rw [ncard_neighborSet_attachLeaf_of_ne hu hw hadj (hbip.right_subset_verts hy) hyu]
    exact hY_deg y ⟨hy, hyu⟩

/-- Deleting a degree-`1` vertex `y₀ ∈ Y` from a finite bipartite subtree `T` preserves tree
structure, restricts the bipartition to `(X, Y \ {y₀})`, and leaves the neighbor-set `ncard` of
every remaining vertex in `Y \ {y₀}` unchanged. -/
theorem deleteVerts_singleton_of_leaf [Finite V] {G : SimpleGraph V} {T : G.Subgraph}
    {X Y : Set V} {y₀ : V} (hTree : T.coe.IsTree) (hbip : IsBipartiteOn T X Y) (hy₀ : y₀ ∈ Y)
    (hy₀_deg : (T.neighborSet y₀).ncard = 1) :
    (T.deleteVerts {y₀}).coe.IsTree ∧
      IsBipartiteOn (T.deleteVerts {y₀}) X (Y \ {y₀}) ∧
      ∀ y ∈ Y \ {y₀}, ((T.deleteVerts {y₀}).neighborSet y).ncard = (T.neighborSet y).ncard := by
  have hy₀_not_X : y₀ ∉ X := Set.disjoint_right.mp hbip.disjoint hy₀
  obtain ⟨x₀, hx₀_adj⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by rw [hy₀_deg]; decide)
  have : Nonempty {v : T.verts // v.1 ∉ ({y₀} : Set V)} :=
    ⟨⟨⟨x₀, T.edge_vert hx₀_adj.symm⟩, Set.notMem_singleton_iff.mpr hx₀_adj.ne.symm⟩⟩
  have hpre : (T.coe.induce {v : T.verts | v.1 ∉ ({y₀} : Set V)}).Preconnected := by
    refine hTree.connected.preconnected.induce_of_degree_eq_one fun v hv ↦ ?_
    have hvy₀ : v.1 = y₀ := by
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, not_not] at hv
      exact hv
    have hnc : (T.coe.neighborSet v).ncard ≤ 1 := by
      rw [ncard_coe_neighborSet T v.2, hvy₀, hy₀_deg]
    exact ((Set.ncard_le_one_iff_eq (Set.toFinite _)).mp hnc).elim
      (fun he ↦ he ▸ Set.subsingleton_empty) (fun ⟨z, hz⟩ ↦ hz ▸ Set.subsingleton_singleton)
  have hTree' : (T.deleteVerts {y₀}).coe.IsTree :=
    (T.coeDeleteVertsIso {y₀}).isTree_iff.mpr ⟨⟨hpre⟩, hTree.isAcyclic.induce _⟩
  refine ⟨hTree', ⟨?_, hbip.disjoint.mono_right Set.sdiff_subset, ?_⟩, ?_⟩
  · ext v
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
      Subgraph.deleteVerts_verts, ← hbip.union_eq]
    exact ⟨fun h ↦ h.elim (fun hvX ↦ ⟨.inl hvX, fun hv_eq ↦ hy₀_not_X (hv_eq ▸ hvX)⟩)
      (fun ⟨hvY, hne⟩ ↦ ⟨.inr hvY, hne⟩),
      fun ⟨hvXY, hne⟩ ↦ hvXY.elim .inl (fun hvY ↦ .inr ⟨hvY, hne⟩)⟩
  · intro a b hab
    rw [Subgraph.deleteVerts_adj] at hab
    rcases hbip.mem_of_adj hab.2.2.2.2 with ⟨haX, hbY⟩ | ⟨haY, hbX⟩
    exacts [.inl ⟨haX, hbY, hab.2.2.2.1⟩, .inr ⟨⟨haY, hab.2.1⟩, hbX⟩]
  · rintro y ⟨hyY, hy_ne⟩
    congr 1
    ext z
    simp only [Subgraph.mem_neighborSet, Subgraph.deleteVerts_adj, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.2.2.2.2, fun hadj ↦ ?_⟩
    have hzX : z ∈ X :=
      (hbip.mem_of_adj hadj).elim
        (fun ⟨hyX, _⟩ ↦ (Set.disjoint_left.mp hbip.disjoint hyX hyY).elim) And.right
    exact ⟨hbip.right_subset_verts hyY, hy_ne, hbip.left_subset_verts hzX,
      fun hzy ↦ hy₀_not_X (hzy ▸ hzX), hadj⟩

end BridgeJoinAndAttachLeaf

end Papers.arxiv_2408_07056
