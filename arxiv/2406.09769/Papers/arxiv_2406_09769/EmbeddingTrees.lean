module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Linjian Ma, Matthew Fishman, Miles Stoudenmire, Edgar Solomonik,
   "Approximate Contraction of Arbitrary Tensor Networks with a Flexible and Efficient Density
   Matrix Algorithm", arXiv:2406.09769 (v3), https://arxiv.org/abs/2406.09769, DOI
   10.22331/q-2024-12-27-1580, Quantum 8, 1580 (2024). Original paper copyright (c) 2024 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Contraction Trees and Embedding Trees (`arXiv:2406.09769v3`)

Graph partitionings, binary contraction trees, sub-contraction paths, and MPS/comb embedding
trees with their canonical `SimpleGraph` realizations (`IsTree` and vertex degrees):

1. **Graph partitions and contraction trees (`IsGraphPartition`, `ContractionTree`,
   `subContractionPath`)**: binary contraction trees over a vertex partitioning and the
   sub-contraction path `path(T^(V), V')` of sibling partitions contracted along an ancestor spine.
2. **MPS and comb embedding trees (`RootedBinaryTree`, `mpsTree`, `mpsEmbeddingTree`,
   `combEmbeddingTree`)**: left-associative unbalanced MPS trees, concatenated-ordering MPS
   embedding trees, spine-connected comb embedding trees, canonical `SimpleGraph` realizations
   (`IsTree`, order-3 non-root internal vertices), and depth advantage.

## Main declarations

* `Papers.arxiv_2406_09769.IsGraphPartition`, `Papers.arxiv_2406_09769.ContractionTree`,
  `Papers.arxiv_2406_09769.subContractionPath`,
  `Papers.arxiv_2406_09769.subContractionPath_partition`.
* `Papers.arxiv_2406_09769.RootedBinaryTree`, `Papers.arxiv_2406_09769.mpsTree`,
  `Papers.arxiv_2406_09769.mpsEmbeddingTree`, `Papers.arxiv_2406_09769.combEmbeddingTree`,
  `Papers.arxiv_2406_09769.combEmbeddingTree_depth_lt_mpsEmbeddingTree_depth`.
* `Papers.arxiv_2406_09769.TreePath`, `Papers.arxiv_2406_09769.RootedBinaryTree.toSimpleGraph`,
  `Papers.arxiv_2406_09769.RootedBinaryTree.toSimpleGraph_isTree`,
  `Papers.arxiv_2406_09769.RootedBinaryTree.degree_eq`.

## Source correspondence

* `method.tex:11-16, 134-141` (`subsec:Def`, `subsec:embed_tree`): `IsGraphPartition`,
  `ContractionTree`, `subContractionPath`, `combEmbeddingTree_depth_lt_mpsEmbeddingTree_depth`.
* `appendix_tree_def.tex:5-22` (`def:unbalanced`, `def:embed_mps`, `def:embed_comb`): `mpsTree`,
  `mpsEmbeddingTree`, `combEmbeddingTree`.
* `2d.tex:15`, `method.tex:66`: `RootedBinaryTree.toSimpleGraph_isTree`,
  `RootedBinaryTree.degree_eq`.

## Formalization notes

None in the definitions modeled here.
-/

public section

namespace Papers.arxiv_2406_09769

/-! ### 1. Graph Partitionings, Contraction Trees, and Sub-Contraction Paths -/

section ContractionTrees

/-- A partitioning `V_1, ..., V_N` of vertex set `V` into nonempty pairwise disjoint parts
(`method.tex:11`). -/
def IsGraphPartition {V : Type*} {N : ℕ}
    (part : Fin N → Finset V) : Prop :=
  (∀ i : Fin N, (part i).Nonempty) ∧
    (∀ i j : Fin N, i ≠ j → Disjoint (part i) (part j)) ∧
    (∀ v : V, ∃ i : Fin N, v ∈ part i)

theorem isGraphPartition_def {V : Type*} {N : ℕ}
    (part : Fin N → Finset V) :
    IsGraphPartition part ↔
      (∀ i : Fin N, (part i).Nonempty) ∧
      (∀ i j : Fin N, i ≠ j → Disjoint (part i) (part j)) ∧
      (∀ v : V, ∃ i : Fin N, v ∈ part i) := Iff.rfl

/-- Directed binary contraction tree `T^(V)` whose leaves are vertex subsets (`method.tex:12-13`).
-/
inductive ContractionTree (V : Type*) where
  | leaf (S : Finset V) : ContractionTree V
  | node (left right : ContractionTree V) : ContractionTree V

/-- Vertex subset represented by a node/subtree of `ContractionTree V`. -/
def ContractionTree.verts {V : Type*} [DecidableEq V] : ContractionTree V → Finset V
  | .leaf S => S
  | .node l r => l.verts ∪ r.verts

@[simp] theorem ContractionTree.verts_leaf {V : Type*} [DecidableEq V] (S : Finset V) :
    (ContractionTree.leaf S).verts = S := by
  simp only [ContractionTree.verts]

@[simp] theorem ContractionTree.verts_node {V : Type*} [DecidableEq V]
    (l r : ContractionTree V) : (ContractionTree.node l r).verts = l.verts ∪ r.verts := by
  simp only [ContractionTree.verts]

/-- List of leaf vertex subsets of a `ContractionTree V`. -/
def ContractionTree.leaves {V : Type*} : ContractionTree V → List (Finset V)
  | .leaf S => [S]
  | .node l r => l.leaves ++ r.leaves

@[simp] theorem ContractionTree.leaves_leaf {V : Type*} (S : Finset V) :
    (ContractionTree.leaf S).leaves = [S] := by
  simp only [ContractionTree.leaves]

@[simp] theorem ContractionTree.leaves_node {V : Type*} (l r : ContractionTree V) :
    (ContractionTree.node l r).leaves = l.leaves ++ r.leaves := by
  simp only [ContractionTree.leaves]

/-- Every node combines two disjoint vertex subsets (`method.tex:12`). -/
def ContractionTree.DisjointSplits {V : Type*} [DecidableEq V] : ContractionTree V → Prop
  | .leaf _ => True
  | .node l r => l.DisjointSplits ∧ r.DisjointSplits ∧ Disjoint l.verts r.verts

theorem ContractionTree.disjointSplits_node {V : Type*} [DecidableEq V]
    {l r : ContractionTree V} :
    (ContractionTree.node l r).DisjointSplits ↔
      l.DisjointSplits ∧ r.DisjointSplits ∧ Disjoint l.verts r.verts := Iff.rfl

/-- Sub-contraction path `path(T^(V), V')`: ordered list of sibling vertex subsets contracted
against the ancestor spine containing `V'`, ordered bottom-up from child to root (`method.tex:14`).
Returns `none` if no subtree has vertex set `V'`. -/
def subContractionPath {V : Type*} [DecidableEq V] (T : ContractionTree V) (V' : Finset V) :
    Option (List (Finset V)) :=
  match T with
  | .leaf S => if S = V' then some [] else none
  | .node l r =>
    if l.verts ∪ r.verts = V' then some []
    else match subContractionPath l V' with
      | some ps => some (ps ++ [r.verts])
      | none => match subContractionPath r V' with
        | some ps => some (ps ++ [l.verts])
        | none => none

theorem subContractionPath_leaf_self {V : Type*} [DecidableEq V] (S : Finset V) :
    subContractionPath (ContractionTree.leaf S) S = some [] := by
  simp [subContractionPath]

/-- Any valid sub-contraction path `U₁, ..., Uₙ` partitions `T.verts \ V'` into pairwise disjoint
sibling sets whose union with `V'` is `T.verts`. -/
theorem subContractionPath_partition {V : Type*} [DecidableEq V] (T : ContractionTree V)
    (hT : T.DisjointSplits) (V' : Finset V) (ps : List (Finset V))
    (hps : subContractionPath T V' = some ps) :
    (ps.Pairwise Disjoint) ∧ (∀ U ∈ ps, Disjoint V' U) ∧
      (V' ∪ ps.foldr (· ∪ ·) ∅ = T.verts) := by
  induction T generalizing ps with
  | leaf S =>
    simp only [subContractionPath] at hps
    split_ifs at hps with h
    · cases hps; subst h; simp
  | node l r ihl ihr =>
    obtain ⟨hl, hr, hdisj⟩ := hT
    simp only [subContractionPath] at hps
    split_ifs at hps with htop
    · cases hps; refine ⟨.nil, fun _ hmem ↦ by simp at hmem, ?_⟩
      simpa using htop.symm
    · cases hL : subContractionPath l V' with
      | some psl =>
        rw [hL] at hps
        cases hps
        obtain ⟨hpw, hdv, hu⟩ := ihl hl psl hL
        have hV'_sub : V' ⊆ l.verts := by
          intro x hx
          rw [← hu]
          exact Finset.mem_union_left _ hx
        have hps_sub : ∀ U ∈ psl, U ⊆ l.verts := fun U hU ↦ by
          intro x hx
          rw [← hu]
          refine Finset.mem_union_right _ ?_
          clear hpw hdv hu hV'_sub hL
          induction psl with
          | nil => simp at hU
          | cons a as ihas =>
            rcases List.mem_cons.mp hU with rfl | hmem
            · exact Finset.mem_union_left _ hx
            · exact Finset.mem_union_right _ (ihas hmem)
        refine ⟨List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _,
            fun U hU _ hR ↦ ?_⟩, fun U hU ↦ ?_, ?_⟩
        · rw [List.mem_singleton] at hR; subst hR
          exact Finset.disjoint_of_subset_left (hps_sub U hU) hdisj
        · rcases List.mem_append.mp hU with hU' | hR
          · exact hdv U hU'
          · rw [List.mem_singleton] at hR; subst hR
            exact Finset.disjoint_of_subset_left hV'_sub hdisj
        · rw [List.foldr_append, List.foldr_cons, List.foldr_nil, Finset.union_empty]
          have hfold : ∀ as : List (Finset V),
              List.foldr (· ∪ ·) r.verts as = List.foldr (· ∪ ·) ∅ as ∪ r.verts := by
            intro as
            induction as with
            | nil => simp
            | cons a as' ih' => simp [ih', Finset.union_assoc]
          rw [hfold, ← Finset.union_assoc, hu]
          rfl
      | none =>
        rw [hL] at hps
        cases hR : subContractionPath r V' with
        | none => rw [hR] at hps; cases hps
        | some psr =>
          rw [hR] at hps
          cases hps
          obtain ⟨hpw, hdv, hu⟩ := ihr hr psr hR
          have hV'_sub : V' ⊆ r.verts := by
            intro x hx
            rw [← hu]
            exact Finset.mem_union_left _ hx
          have hps_sub : ∀ U ∈ psr, U ⊆ r.verts := fun U hU ↦ by
            intro x hx
            rw [← hu]
            refine Finset.mem_union_right _ ?_
            clear hpw hdv hu hV'_sub hL hR
            induction psr with
            | nil => simp at hU
            | cons a as ihas =>
              rcases List.mem_cons.mp hU with rfl | hmem
              · exact Finset.mem_union_left _ hx
              · exact Finset.mem_union_right _ (ihas hmem)
          refine ⟨List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _,
              fun U hU _ hL' ↦ ?_⟩, fun U hU ↦ ?_, ?_⟩
          · rw [List.mem_singleton] at hL'; subst hL'
            exact (Finset.disjoint_of_subset_right (hps_sub U hU) hdisj).symm
          · rcases List.mem_append.mp hU with hU' | hL'
            · exact hdv U hU'
            · rw [List.mem_singleton] at hL'; subst hL'
              exact (Finset.disjoint_of_subset_right hV'_sub hdisj).symm
          · rw [List.foldr_append, List.foldr_cons, List.foldr_nil, Finset.union_empty]
            have hfold : ∀ as : List (Finset V),
                List.foldr (· ∪ ·) l.verts as = List.foldr (· ∪ ·) ∅ as ∪ l.verts := by
              intro as
              induction as with
              | nil => simp
              | cons a as' ih' => simp [ih', Finset.union_assoc]
            rw [hfold, ← Finset.union_assoc, hu, ContractionTree.verts_node, Finset.union_comm]

end ContractionTrees

/-! ### 2. MPS and Comb Embedding Trees (`def:unbalanced`, `def:embed_mps`, `def:embed_comb`) -/

section EmbeddingTrees

/-- Full rooted binary tree whose leaves carry labels in `L` (`appendix_tree_def.tex:5-22`). -/
inductive RootedBinaryTree (L : Type*) where
  | leaf (x : L) : RootedBinaryTree L
  | node (left right : RootedBinaryTree L) : RootedBinaryTree L

/-- List of leaves of a `RootedBinaryTree` in left-to-right traversal order. -/
def RootedBinaryTree.leaves {L : Type*} : RootedBinaryTree L → List L
  | .leaf x => [x]
  | .node l r => l.leaves ++ r.leaves

@[simp] theorem RootedBinaryTree.leaves_leaf {L : Type*} (x : L) :
    (RootedBinaryTree.leaf x).leaves = [x] := by
  simp only [RootedBinaryTree.leaves]

@[simp] theorem RootedBinaryTree.leaves_node {L : Type*} (l r : RootedBinaryTree L) :
    (RootedBinaryTree.node l r).leaves = l.leaves ++ r.leaves := by
  simp only [RootedBinaryTree.leaves]

/-- Number of non-leaf (internal) nodes in a `RootedBinaryTree`. -/
def RootedBinaryTree.internalCount {L : Type*} : RootedBinaryTree L → ℕ
  | .leaf _ => 0
  | .node l r => l.internalCount + r.internalCount + 1

/-- Depth (height, maximum root-to-leaf edge count) of a `RootedBinaryTree`. -/
def RootedBinaryTree.depth {L : Type*} : RootedBinaryTree L → ℕ
  | .leaf _ => 0
  | .node l r => max l.depth r.depth + 1

@[simp] theorem RootedBinaryTree.depth_leaf {L : Type*} (x : L) :
    (RootedBinaryTree.leaf x).depth = 0 := by
  simp only [RootedBinaryTree.depth]

@[simp] theorem RootedBinaryTree.depth_node {L : Type*} (l r : RootedBinaryTree L) :
    (RootedBinaryTree.node l r).depth = max l.depth r.depth + 1 := by
  simp only [RootedBinaryTree.depth]

/-- Full binary tree invariant: in any `RootedBinaryTree`, `internalCount + 1 = leaves.length`. -/
theorem RootedBinaryTree.internalCount_add_one {L : Type*} (T : RootedBinaryTree L) :
    T.internalCount + 1 = T.leaves.length := by
  induction T with
  | leaf x => simp [RootedBinaryTree.internalCount]
  | node l r ihl ihr =>
    simp only [RootedBinaryTree.internalCount, RootedBinaryTree.leaves_node, List.length_append]
    omega

/-- Left-associative spine combining a nonempty list of subtrees into a single `RootedBinaryTree`.
-/
def spineFold {L : Type*} (hd : RootedBinaryTree L) (tl : List (RootedBinaryTree L)) :
    RootedBinaryTree L :=
  tl.foldl RootedBinaryTree.node hd

/-- **MPS tree** (`def:unbalanced`, `appendix_tree_def.tex:5-10`): maximally unbalanced full binary
tree on a nonempty ordered list `x :: xs`, connecting `x₁` and `x₂` at the first non-leaf node and
attaching each `x_{i+1}` sequentially. -/
def mpsTree {L : Type*} (hd : L) (tl : List L) : RootedBinaryTree L :=
  spineFold (.leaf hd) (tl.map RootedBinaryTree.leaf)

theorem mpsTree_leaves {L : Type*} (hd : L) (tl : List L) :
    (mpsTree hd tl).leaves = hd :: tl := by
  have hgen : ∀ (acc : RootedBinaryTree L) (ys : List L),
      (ys.foldl (fun t y ↦ RootedBinaryTree.node t (.leaf y)) acc).leaves = acc.leaves ++ ys := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, ih, RootedBinaryTree.leaves_node, RootedBinaryTree.leaves_leaf,
        List.append_assoc, List.cons_append, List.nil_append]
  have hmap : (tl.map RootedBinaryTree.leaf).foldl RootedBinaryTree.node (.leaf hd) =
      tl.foldl (fun t y ↦ RootedBinaryTree.node t (.leaf y)) (.leaf hd) := by
    rw [List.foldl_map]
  rw [mpsTree, spineFold, hmap, hgen]
  simp

theorem mpsTree_internalCount {L : Type*} (hd : L) (tl : List L) :
    (mpsTree hd tl).internalCount = tl.length := by
  have h := (mpsTree hd tl).internalCount_add_one
  rw [mpsTree_leaves, List.length_cons] at h
  omega

theorem mpsTree_depth {L : Type*} (hd : L) (tl : List L) :
    (mpsTree hd tl).depth = tl.length := by
  have hgen : ∀ (acc : RootedBinaryTree L) (ys : List L),
      (ys.foldl (fun t y ↦ RootedBinaryTree.node t (.leaf y)) acc).depth =
        acc.depth + ys.length := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, ih, RootedBinaryTree.depth_node, RootedBinaryTree.depth_leaf,
        List.length_cons]
      omega
  have hmap : (tl.map RootedBinaryTree.leaf).foldl RootedBinaryTree.node (.leaf hd) =
      tl.foldl (fun t y ↦ RootedBinaryTree.node t (.leaf y)) (.leaf hd) := by
    rw [List.foldl_map]
  rw [mpsTree, spineFold, hmap, hgen]
  simp

/-- **MPS embedding tree** (`def:embed_mps`, `appendix_tree_def.tex:12-16`): MPS tree over the
concatenated linear ordering of edge sets `(E₁, ..., E_{n_s})`. -/
def mpsEmbeddingTree {L : Type*} (hd : L × List L) (tl : List (L × List L)) :
    RootedBinaryTree L :=
  mpsTree hd.1 (hd.2 ++ tl.flatMap (fun p ↦ p.1 :: p.2))

theorem mpsEmbeddingTree_leaves {L : Type*} (hd : L × List L) (tl : List (L × List L)) :
    (mpsEmbeddingTree hd tl).leaves = (hd :: tl).flatMap (fun p ↦ p.1 :: p.2) := by
  rw [mpsEmbeddingTree, mpsTree_leaves]
  simp

/-- **Comb embedding tree** (`def:embed_comb`, `appendix_tree_def.tex:18-22`): each edge set `Eᵢ`
forms an MPS branch `Tᵢ`, and a spine MPS tree connects the roots of `T₁, ..., T_{n_s}`. -/
def combEmbeddingTree {L : Type*} (hd : L × List L) (tl : List (L × List L)) :
    RootedBinaryTree L :=
  spineFold (mpsTree hd.1 hd.2) (tl.map fun p ↦ mpsTree p.1 p.2)

theorem combEmbeddingTree_leaves {L : Type*} (hd : L × List L) (tl : List (L × List L)) :
    (combEmbeddingTree hd tl).leaves = (hd :: tl).flatMap (fun p ↦ p.1 :: p.2) := by
  have hgen : ∀ (acc : RootedBinaryTree L) (ts : List (RootedBinaryTree L)),
      (ts.foldl RootedBinaryTree.node acc).leaves =
        acc.leaves ++ ts.flatMap RootedBinaryTree.leaves := by
    intro acc ts
    induction ts generalizing acc with
    | nil => simp
    | cons t ts ih =>
      simp only [List.foldl_cons, ih, RootedBinaryTree.leaves_node, List.flatMap_cons,
        List.append_assoc]
  rw [combEmbeddingTree, spineFold, hgen, mpsTree_leaves, List.flatMap_map, List.flatMap_cons]
  congr 1
  exact List.flatMap_congr fun p _ ↦ mpsTree_leaves p.1 p.2

/-- Strict depth advantage of a comb embedding tree over an MPS embedding tree when there are at
least two edge blocks (`tl ≠ []`) and the blocks have size at least `2` (`method.tex:137`). -/
theorem combEmbeddingTree_depth_lt_mpsEmbeddingTree_depth {L : Type*} (hd : L × List L)
    (tl : List (L × List L)) (k : ℕ) (hk : 2 ≤ k) (htl : tl ≠ [])
    (hhd : hd.2.length + 1 = k) (htl_len : ∀ p ∈ tl, p.2.length + 1 = k) :
    (combEmbeddingTree hd tl).depth < (mpsEmbeddingTree hd tl).depth := by
  have hcomb_depth : ∀ (acc : RootedBinaryTree L) (ts : List (RootedBinaryTree L)),
      (∀ t ∈ ts, t.depth ≤ k - 1) → acc.depth = k - 1 →
      (ts.foldl RootedBinaryTree.node acc).depth ≤ (k - 1) + ts.length := by
    intro acc ts hts hacc
    have haux : ∀ (a : RootedBinaryTree L) (us : List (RootedBinaryTree L)),
        (∀ t ∈ us, t.depth ≤ k - 1) →
        (us.foldl RootedBinaryTree.node a).depth ≤ max a.depth (k - 1) + us.length := by
      intro a us
      induction us generalizing a with
      | nil => intro _; simp
      | cons t us' ih =>
        intro hus
        simp only [List.foldl_cons, List.length_cons]
        have ht : t.depth ≤ k - 1 := hus t (List.mem_cons_self)
        have hstep := ih (.node a t) (fun u hu ↦ hus u (List.mem_cons_of_mem _ hu))
        simp only [RootedBinaryTree.depth_node] at hstep
        omega
    have hres := haux acc ts hts
    rwa [hacc, max_self] at hres
  have hmps_len : (mpsEmbeddingTree hd tl).depth = (tl.length + 1) * k - 1 := by
    rw [mpsEmbeddingTree, mpsTree_depth, List.length_append]
    have hflat : (tl.flatMap fun p ↦ p.1 :: p.2).length = tl.length * k := by
      clear hcomb_depth hhd hk htl
      induction tl with
      | nil => simp
      | cons p ps ih =>
        have hp : p.2.length + 1 = k := htl_len p List.mem_cons_self
        have hps := ih (fun q hq ↦ htl_len q (List.mem_cons_of_mem _ hq))
        simp only [List.flatMap_cons, List.length_append, List.length_cons, hps]
        rw [Nat.succ_mul]
        omega
    rw [hflat, Nat.add_one_mul]
    omega
  have hc : (combEmbeddingTree hd tl).depth ≤ (k - 1) + tl.length := by
    rw [combEmbeddingTree, spineFold, List.foldl_map]
    have hsub : ∀ p ∈ tl, (mpsTree p.1 p.2).depth ≤ k - 1 := fun p hp ↦ by
      rw [mpsTree_depth]
      have := htl_len p hp
      omega
    have hacc : (mpsTree hd.1 hd.2).depth = k - 1 := by rw [mpsTree_depth]; omega
    have := hcomb_depth (mpsTree hd.1 hd.2) (tl.map fun p ↦ mpsTree p.1 p.2) (by
      intro t ht; rcases List.mem_map.mp ht with ⟨p, hp, rfl⟩; exact hsub p hp) hacc
    simpa [List.length_map, List.foldl_map] using this
  rw [hmps_len]
  have htl_pos : 1 ≤ tl.length := List.length_pos_of_ne_nil htl
  have hmul : (k - 1) + tl.length + 1 < (tl.length + 1) * k := by
    have h2 : tl.length * 2 ≤ tl.length * k := Nat.mul_le_mul_left _ hk
    rw [Nat.add_one_mul]
    omega
  omega

/-- Vertex type for turning a `RootedBinaryTree L` into an undirected `SimpleGraph`: paths from the
root (`List Bool`) distinguish every node unambiguously, even if leaf labels collide or only one
exists. -/
inductive TreePath (L : Type*) : RootedBinaryTree L → Type _ where
  | here {t : RootedBinaryTree L} : TreePath L t
  | left {l r : RootedBinaryTree L} : TreePath L l → TreePath L (.node l r)
  | right {l r : RootedBinaryTree L} : TreePath L r → TreePath L (.node l r)

/-- Computable `DecidableEq` for `TreePath L T` without requiring `[DecidableEq L]`. -/
@[instance_reducible] def TreePath.decidableEq {L : Type*} :
    {T : RootedBinaryTree L} → (u v : TreePath L T) → Decidable (u = v)
  | _, .here, .here => isTrue rfl
  | _, .here, .left _ => isFalse (by intro h; cases h)
  | _, .here, .right _ => isFalse (by intro h; cases h)
  | _, .left _, .here => isFalse (by intro h; cases h)
  | _, .right _, .here => isFalse (by intro h; cases h)
  | _, .left _, .right _ => isFalse (by intro h; cases h)
  | _, .right _, .left _ => isFalse (by intro h; cases h)
  | .node l _, .left p, .left q =>
    match TreePath.decidableEq p q with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun hh ↦ h (TreePath.left.inj hh))
  | .node _ r, .right p, .right q =>
    match TreePath.decidableEq p q with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun hh ↦ h (TreePath.right.inj hh))

instance instDecidableEqTreePath {L : Type*} {T : RootedBinaryTree L} :
    DecidableEq (TreePath L T) :=
  TreePath.decidableEq

/-- Predicate checking whether a `TreePath` points to the root of its subtree. -/
def TreePath.isHere {L : Type*} : {T : RootedBinaryTree L} → TreePath L T → Bool
  | _, .here => true
  | _, .left _ => false
  | _, .right _ => false

@[simp] theorem TreePath.isHere_here {L : Type*} {T : RootedBinaryTree L} :
    (TreePath.here : TreePath L T).isHere = true := by
  simp only [TreePath.isHere]

@[simp] theorem TreePath.isHere_left {L : Type*} {l r : RootedBinaryTree L}
    (p : TreePath L l) : (TreePath.left p : TreePath L (.node l r)).isHere = false := by
  simp only [TreePath.isHere]

@[simp] theorem TreePath.isHere_right {L : Type*} {l r : RootedBinaryTree L}
    (p : TreePath L r) : (TreePath.right p : TreePath L (.node l r)).isHere = false := by
  simp only [TreePath.isHere]

@[simp] theorem TreePath.isHere_eq_true_iff {L : Type*} {T : RootedBinaryTree L}
    (u : TreePath L T) : u.isHere = true ↔ u = .here := by
  cases u <;> simp

/-- Parent-child adjacency relation on `TreePath L T`. -/
def TreePath.adj {L : Type*} : {T : RootedBinaryTree L} → TreePath L T → TreePath L T → Prop
  | .leaf _, _, _ => False
  | .node _ _, .here, .here => False
  | .node _ _, .here, .left q => q.isHere = true
  | .node _ _, .here, .right q => q.isHere = true
  | .node _ _, .left p, .here => p.isHere = true
  | .node _ _, .right p, .here => p.isHere = true
  | .node _ _, .left p, .left q => p.adj q
  | .node _ _, .right p, .right q => p.adj q
  | .node _ _, .left _, .right _ => False
  | .node _ _, .right _, .left _ => False

@[simp] theorem TreePath.adj_leaf {L : Type*} (x : L)
    (u v : TreePath L (.leaf x)) : u.adj v ↔ False := by
  simp only [TreePath.adj]

@[simp] theorem TreePath.adj_here_here {L : Type*} (l r : RootedBinaryTree L) :
    (TreePath.here : TreePath L (.node l r)).adj .here ↔ False := by
  simp only [TreePath.adj]

@[simp] theorem TreePath.adj_here_left {L : Type*} {l r : RootedBinaryTree L}
    (q : TreePath L l) :
    (TreePath.here : TreePath L (.node l r)).adj (.left q) ↔ q = .here := by
  simp only [TreePath.adj, TreePath.isHere_eq_true_iff]

@[simp] theorem TreePath.adj_here_right {L : Type*} {l r : RootedBinaryTree L}
    (q : TreePath L r) :
    (TreePath.here : TreePath L (.node l r)).adj (.right q) ↔ q = .here := by
  simp only [TreePath.adj, TreePath.isHere_eq_true_iff]

@[simp] theorem TreePath.adj_left_here {L : Type*} {l r : RootedBinaryTree L}
    (p : TreePath L l) :
    (TreePath.left p : TreePath L (.node l r)).adj .here ↔ p = .here := by
  simp only [TreePath.adj, TreePath.isHere_eq_true_iff]

@[simp] theorem TreePath.adj_right_here {L : Type*} {l r : RootedBinaryTree L}
    (p : TreePath L r) :
    (TreePath.right p : TreePath L (.node l r)).adj .here ↔ p = .here := by
  simp only [TreePath.adj, TreePath.isHere_eq_true_iff]

@[simp] theorem TreePath.adj_left_left {L : Type*} {l r : RootedBinaryTree L}
    (p q : TreePath L l) :
    (TreePath.left p : TreePath L (.node l r)).adj (.left q) ↔ p.adj q := by
  simp only [TreePath.adj]

@[simp] theorem TreePath.adj_right_right {L : Type*} {l r : RootedBinaryTree L}
    (p q : TreePath L r) :
    (TreePath.right p : TreePath L (.node l r)).adj (.right q) ↔ p.adj q := by
  simp only [TreePath.adj]

@[simp] theorem TreePath.adj_left_right {L : Type*} {l r : RootedBinaryTree L}
    (p : TreePath L l) (q : TreePath L r) :
    (TreePath.left p : TreePath L (.node l r)).adj (.right q) ↔ False := by
  simp only [TreePath.adj]

@[simp] theorem TreePath.adj_right_left {L : Type*} {l r : RootedBinaryTree L}
    (p : TreePath L r) (q : TreePath L l) :
    (TreePath.right p : TreePath L (.node l r)).adj (.left q) ↔ False := by
  simp only [TreePath.adj]

theorem TreePath.adj_symm {L : Type*} {T : RootedBinaryTree L} {u v : TreePath L T} :
    u.adj v → v.adj u := by
  induction T with
  | leaf _ => cases u; cases v; simp
  | node l r ihl ihr =>
    cases u <;> cases v <;> simp only [TreePath.adj_here_here, TreePath.adj_here_left,
      TreePath.adj_here_right, TreePath.adj_left_here, TreePath.adj_right_here,
      TreePath.adj_left_left, TreePath.adj_right_right, TreePath.adj_left_right,
      TreePath.adj_right_left, imp_self] <;> first | exact ihl | exact ihr

theorem TreePath.adj_irrefl {L : Type*} {T : RootedBinaryTree L} (u : TreePath L T) :
    ¬ u.adj u := by
  induction T with
  | leaf _ => cases u; simp
  | node l r ihl ihr =>
    cases u with
    | here => simp
    | left p => simpa using ihl p
    | right p => simpa using ihr p

/-- Undirected `SimpleGraph` realization of a `RootedBinaryTree L` (`def:unbalanced`, `2d.tex:15`).
-/
def RootedBinaryTree.toSimpleGraph {L : Type*} (T : RootedBinaryTree L) :
    SimpleGraph (TreePath L T) where
  Adj u v := u.adj v
  symm := ⟨fun _ _ h ↦ TreePath.adj_symm h⟩
  loopless := ⟨TreePath.adj_irrefl⟩

@[simp] theorem RootedBinaryTree.toSimpleGraph_adj {L : Type*} {T : RootedBinaryTree L}
    {u v : TreePath L T} : T.toSimpleGraph.Adj u v ↔ u.adj v := by
  simp only [RootedBinaryTree.toSimpleGraph]

/-- Computable `DecidableRel` instance for `TreePath.adj`. -/
@[instance_reducible] def TreePath.decidableAdj {L : Type*} :
    (T : RootedBinaryTree L) → DecidableRel (TreePath.adj (L := L) (T := T))
  | .leaf x, u, v =>
    isFalse (by simp [TreePath.adj_leaf])
  | .node l r, .here, .here =>
    isFalse (by simp [TreePath.adj_here_here])
  | .node _ _, .here, .left q =>
    decidable_of_iff (q = .here) (TreePath.adj_here_left q).symm
  | .node _ _, .here, .right q =>
    decidable_of_iff (q = .here) (TreePath.adj_here_right q).symm
  | .node _ _, .left p, .here =>
    decidable_of_iff (p = .here) (TreePath.adj_left_here p).symm
  | .node _ _, .right p, .here =>
    decidable_of_iff (p = .here) (TreePath.adj_right_here p).symm
  | .node l _, .left p, .left q =>
    let _ := TreePath.decidableAdj l p q
    decidable_of_iff (p.adj q) (TreePath.adj_left_left p q).symm
  | .node _ r, .right p, .right q =>
    let _ := TreePath.decidableAdj r p q
    decidable_of_iff (p.adj q) (TreePath.adj_right_right p q).symm
  | .node _ _, .left p, .right q =>
    isFalse (by simp [TreePath.adj_left_right])
  | .node _ _, .right p, .left q =>
    isFalse (by simp [TreePath.adj_right_left])

instance instDecidableRelToSimpleGraphAdj {L : Type*} (T : RootedBinaryTree L) :
    DecidableRel T.toSimpleGraph.Adj := fun u v ↦
  let _ := TreePath.decidableAdj T u v
  decidable_of_iff (u.adj v) (RootedBinaryTree.toSimpleGraph_adj).symm

noncomputable instance instFintypeTreePath {L : Type*} (T : RootedBinaryTree L) :
    Fintype (TreePath L T) := by
  induction T with
  | leaf x => exact ⟨{.here}, fun u ↦ by cases u; simp⟩
  | node l r ihl ihr =>
    let e : TreePath L (.node l r) ≃ Unit ⊕ (TreePath L l ⊕ TreePath L r) :=
      { toFun := fun | .here => Sum.inl () | .left p => Sum.inr (Sum.inl p)
                     | .right p => Sum.inr (Sum.inr p)
        invFun := fun | Sum.inl () => .here | Sum.inr (Sum.inl p) => .left p
                      | Sum.inr (Sum.inr p) => .right p
        left_inv := fun | .here => rfl | .left _ => rfl | .right _ => rfl
        right_inv := fun | Sum.inl () => rfl | Sum.inr (Sum.inl _) => rfl
                         | Sum.inr (Sum.inr _) => rfl }
    exact Fintype.ofEquiv _ e.symm

private def treePath_liftWalk_left {L : Type*} {l r : RootedBinaryTree L}
    {u v : TreePath L l} (w : l.toSimpleGraph.Walk u v) :
    (RootedBinaryTree.node l r).toSimpleGraph.Walk (.left u) (.left v) :=
  w.map
    { toFun := TreePath.left
      map_rel' := fun h ↦ by
        rw [RootedBinaryTree.toSimpleGraph_adj, TreePath.adj_left_left]
        exact (RootedBinaryTree.toSimpleGraph_adj).mp h }

private def treePath_liftWalk_right {L : Type*} {l r : RootedBinaryTree L}
    {u v : TreePath L r} (w : r.toSimpleGraph.Walk u v) :
    (RootedBinaryTree.node l r).toSimpleGraph.Walk (.right u) (.right v) :=
  w.map
    { toFun := TreePath.right
      map_rel' := fun h ↦ by
        rw [RootedBinaryTree.toSimpleGraph_adj, TreePath.adj_right_right]
        exact (RootedBinaryTree.toSimpleGraph_adj).mp h }

private lemma treePath_connected {L : Type*} (T : RootedBinaryTree L) :
    T.toSimpleGraph.Connected := by
  refine @SimpleGraph.Connected.mk _ T.toSimpleGraph ?_ ⟨.here⟩
  suffices hroot : ∀ x : TreePath L T, T.toSimpleGraph.Reachable .here x from
    fun u v ↦ (hroot u).symm.trans (hroot v)
  intro x
  induction T with
  | leaf _ => cases x; exact .refl _
  | node l r ihl ihr =>
    cases x with
    | here => exact .refl _
    | left p =>
      have h1 : (RootedBinaryTree.node l r).toSimpleGraph.Adj .here (.left .here) := by simp
      obtain ⟨w⟩ := ihl p
      exact h1.reachable.trans (treePath_liftWalk_left w).reachable
    | right p =>
      have h1 : (RootedBinaryTree.node l r).toSimpleGraph.Adj .here (.right .here) := by simp
      obtain ⟨w⟩ := ihr p
      exact h1.reachable.trans (treePath_liftWalk_right w).reachable

private lemma treePath_card {L : Type*} (T : RootedBinaryTree L) :
    Fintype.card (TreePath L T) = T.internalCount + T.leaves.length := by
  induction T with
  | leaf x =>
    have : Fintype.card (TreePath L (.leaf x)) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨.here, fun u ↦ by cases u; rfl⟩
    simp [this, RootedBinaryTree.internalCount]
  | node l r ihl ihr =>
    let e : TreePath L (.node l r) ≃ Unit ⊕ (TreePath L l ⊕ TreePath L r) :=
      { toFun := fun | .here => Sum.inl () | .left p => Sum.inr (Sum.inl p)
                     | .right p => Sum.inr (Sum.inr p)
        invFun := fun | Sum.inl () => .here | Sum.inr (Sum.inl p) => .left p
                      | Sum.inr (Sum.inr p) => .right p
        left_inv := fun | .here => rfl | .left _ => rfl | .right _ => rfl
        right_inv := fun | Sum.inl () => rfl | Sum.inr (Sum.inl _) => rfl
                         | Sum.inr (Sum.inr _) => rfl }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_unique, ihl, ihr]
    simp [RootedBinaryTree.internalCount, RootedBinaryTree.leaves_node]
    omega

private lemma treePath_edge_card {L : Type*} (T : RootedBinaryTree L) :
    T.toSimpleGraph.edgeFinset.card + 1 = Fintype.card (TreePath L T) := by
  induction T with
  | leaf x =>
    have hV : Fintype.card (TreePath L (.leaf x)) = 1 := by
      rw [treePath_card]; simp [RootedBinaryTree.internalCount]
    have hE : (RootedBinaryTree.leaf x).toSimpleGraph.edgeFinset = ∅ := by
      ext e
      rcases e with ⟨u, v⟩
      cases u; cases v
      simp
    rw [hE, Finset.card_empty, hV]
  | node l r ihl ihr =>
    rw [treePath_card]
    simp only [RootedBinaryTree.internalCount, RootedBinaryTree.leaves_node, List.length_append]
    have hl : l.toSimpleGraph.edgeFinset.card + 1 = l.internalCount + l.leaves.length := by
      simpa [treePath_card] using ihl
    have hr : r.toSimpleGraph.edgeFinset.card + 1 = r.internalCount + r.leaves.length := by
      simpa [treePath_card] using ihr
    let fL : Sym2 (TreePath L l) → Sym2 (TreePath L (.node l r)) := Sym2.map TreePath.left
    let fR : Sym2 (TreePath L r) → Sym2 (TreePath L (.node l r)) := Sym2.map TreePath.right
    have hfL : Function.Injective fL := Sym2.map.injective fun _ _ h ↦ TreePath.left.inj h
    have hfR : Function.Injective fR := Sym2.map.injective fun _ _ h ↦ TreePath.right.inj h
    have hpart : (RootedBinaryTree.node l r).toSimpleGraph.edgeFinset =
        insert s(.here, .left .here) (insert s(.here, .right .here)
          (l.toSimpleGraph.edgeFinset.image fL ∪ r.toSimpleGraph.edgeFinset.image fR)) := by
      refine Finset.Subset.antisymm ?_ ?_
      · intro e he
        rcases e with ⟨u, v⟩
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          RootedBinaryTree.toSimpleGraph_adj] at he
        cases u <;> cases v
        · simp at he
        · rename_i p
          have hp : p = .here := by simpa using he
          subst hp; simp
        · rename_i p
          have hp : p = .here := by simpa using he
          subst hp; simp
        · rename_i p
          have hp : p = .here := by simpa using he
          subst hp; rw [Sym2.eq_swap]; simp
        · rename_i p q
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
          right; right; left; exact ⟨s(p, q), by simpa using he, rfl⟩
        · simp at he
        · rename_i p
          have hp : p = .here := by simpa using he
          subst hp; rw [Sym2.eq_swap]; simp
        · simp at he
        · rename_i p q
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
          right; right; right; exact ⟨s(p, q), by simpa using he, rfl⟩
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at he
        rcases he with rfl | rfl | ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
        · simp
        · simp
        · rcases e' with ⟨p, q⟩; simpa [fL] using he'
        · rcases e' with ⟨p, q⟩; simpa [fR] using he'
    have hdisj : Disjoint (l.toSimpleGraph.edgeFinset.image fL)
        (r.toSimpleGraph.edgeFinset.image fR) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨⟨a, b⟩, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨⟨c, d⟩, _, h⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    have hnot1 : s((TreePath.here : TreePath L (.node l r)), .left .here) ∉
        insert s((TreePath.here : TreePath L (.node l r)), .right .here)
          (l.toSimpleGraph.edgeFinset.image fL ∪ r.toSimpleGraph.edgeFinset.image fR) := by
      intro h
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at h
      rcases h with h | ⟨⟨a, b⟩, _, he⟩ | ⟨⟨a, b⟩, _, he⟩
      · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · cases h2
        · cases h1
      · rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · cases h2
      · rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · cases h2
    have hnot2 : s((TreePath.here : TreePath L (.node l r)), .right .here) ∉
        l.toSimpleGraph.edgeFinset.image fL ∪ r.toSimpleGraph.edgeFinset.image fR := by
      intro h
      simp only [Finset.mem_union, Finset.mem_image] at h
      rcases h with ⟨⟨a, b⟩, _, he⟩ | ⟨⟨a, b⟩, _, he⟩
      · rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · cases h2
      · rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · cases h2
    rw [hpart, Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hfL,
      Finset.card_image_of_injective _ hfR]
    omega

/-- The `SimpleGraph` realization of any `RootedBinaryTree L` is a finite tree
(`SimpleGraph.IsTree`). -/
theorem RootedBinaryTree.toSimpleGraph_isTree {L : Type*} (T : RootedBinaryTree L) :
    T.toSimpleGraph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨treePath_connected T, ?_⟩
  have he : Nat.card T.toSimpleGraph.edgeSet = T.toSimpleGraph.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card,
      Fintype.card_of_subtype T.toSimpleGraph.edgeFinset (fun _ ↦ SimpleGraph.mem_edgeFinset)]
  rw [he, Nat.card_eq_fintype_card]
  exact treePath_edge_card T

/-- Classification of nodes in `TreePath L T` as leaves vs non-root/root internal vertices. -/
def TreePath.isLeaf {L : Type*} : {T : RootedBinaryTree L} → TreePath L T → Bool
  | .leaf _, .here => true
  | .node _ _, .here => false
  | .node _ _, .left p => p.isLeaf
  | .node _ _, .right p => p.isLeaf

/-- Degree of every vertex in `T.toSimpleGraph`: non-root internal vertices have degree `3`
(`2d.tex:15`, `method.tex:66`), root internal vertex has degree `2` (or `0` for singleton tree), and
leaves have degree `1` (or `0` for singleton tree). -/
theorem RootedBinaryTree.degree_eq {L : Type*} (T : RootedBinaryTree L) :
    ∀ u : TreePath L T,
      T.toSimpleGraph.degree u = if u.isLeaf then
        (match T with | .leaf _ => 0 | .node _ _ => 1)
      else match u with
        | .here => 2
        | .left _ | .right _ => 3 := by
  induction T with
  | leaf x =>
    intro u; cases u
    have hset : (RootedBinaryTree.leaf x).toSimpleGraph.neighborFinset .here = ∅ := by
      ext v; cases v; simp
    rw [SimpleGraph.degree, hset, Finset.card_empty]
    simp [TreePath.isLeaf]
  | node l r ihl ihr =>
    intro u
    cases u with
    | here =>
      have hset : (RootedBinaryTree.node l r).toSimpleGraph.neighborFinset .here =
          {TreePath.left .here, TreePath.right .here} := by
        ext v; cases v <;> simp
      rw [SimpleGraph.degree, hset, Finset.card_pair (by intro h; cases h)]
      simp [TreePath.isLeaf]
    | left p =>
      have ihp := ihl p
      by_cases hp : p = .here
      · subst hp
        have hset : (RootedBinaryTree.node l r).toSimpleGraph.neighborFinset (.left .here) =
            insert .here (Finset.image TreePath.left (l.toSimpleGraph.neighborFinset .here)) := by
          ext v; cases v with
          | here => simp
          | left q =>
            simp only [SimpleGraph.mem_neighborFinset, RootedBinaryTree.toSimpleGraph_adj,
              TreePath.adj_left_left]
            simp only [Finset.mem_insert, Finset.mem_image, SimpleGraph.mem_neighborFinset]
            constructor
            · intro h; right; exact ⟨q, by simpa using h, rfl⟩
            · rintro (h | ⟨q', hq', hqq⟩)
              · cases h
              · cases TreePath.left.inj hqq; simpa using hq'
          | right q => simp
        have hnot : (TreePath.here : TreePath L (.node l r)) ∉
            Finset.image TreePath.left (l.toSimpleGraph.neighborFinset .here) := by
          simp only [Finset.mem_image]; rintro ⟨_, _, h⟩; cases h
        rw [SimpleGraph.degree, hset, Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (fun _ _ h ↦ TreePath.left.inj h)]
        change l.toSimpleGraph.degree .here + 1 = _
        rw [ihp]
        cases l <;> simp [TreePath.isLeaf]
      · have hset : (RootedBinaryTree.node l r).toSimpleGraph.neighborFinset (.left p) =
            Finset.image TreePath.left (l.toSimpleGraph.neighborFinset p) := by
          ext v; cases v with
          | here => simp [hp]
          | left q =>
            simp only [SimpleGraph.mem_neighborFinset, RootedBinaryTree.toSimpleGraph_adj,
              TreePath.adj_left_left]
            simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
            exact ⟨fun h ↦ ⟨q, by simpa using h, rfl⟩,
              fun ⟨q', hq', hqq⟩ ↦ by cases TreePath.left.inj hqq; simpa using hq'⟩
          | right q => simp
        rw [SimpleGraph.degree, hset,
          Finset.card_image_of_injective _ (fun _ _ h ↦ TreePath.left.inj h)]
        change l.toSimpleGraph.degree p = _
        rw [ihp]
        cases l with
        | leaf x => cases p; exact absurd rfl hp
        | node l1 l2 => cases p with
          | here => exact absurd rfl hp
          | left _ => simp [TreePath.isLeaf]
          | right _ => simp [TreePath.isLeaf]
    | right p =>
      have ihp := ihr p
      by_cases hp : p = .here
      · subst hp
        have hset : (RootedBinaryTree.node l r).toSimpleGraph.neighborFinset (.right .here) =
            insert .here (Finset.image TreePath.right (r.toSimpleGraph.neighborFinset .here)) := by
          ext v; cases v with
          | here => simp
          | left q => simp
          | right q =>
            simp only [SimpleGraph.mem_neighborFinset, RootedBinaryTree.toSimpleGraph_adj,
              TreePath.adj_right_right]
            simp only [Finset.mem_insert, Finset.mem_image, SimpleGraph.mem_neighborFinset]
            constructor
            · intro h; right; exact ⟨q, by simpa using h, rfl⟩
            · rintro (h | ⟨q', hq', hqq⟩)
              · cases h
              · cases TreePath.right.inj hqq; simpa using hq'
        have hnot : (TreePath.here : TreePath L (.node l r)) ∉
            Finset.image TreePath.right (r.toSimpleGraph.neighborFinset .here) := by
          simp only [Finset.mem_image]; rintro ⟨_, _, h⟩; cases h
        rw [SimpleGraph.degree, hset, Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (fun _ _ h ↦ TreePath.right.inj h)]
        change r.toSimpleGraph.degree .here + 1 = _
        rw [ihp]
        cases r <;> simp [TreePath.isLeaf]
      · have hset : (RootedBinaryTree.node l r).toSimpleGraph.neighborFinset (.right p) =
            Finset.image TreePath.right (r.toSimpleGraph.neighborFinset p) := by
          ext v; cases v with
          | here => simp [hp]
          | left q => simp
          | right q =>
            simp only [SimpleGraph.mem_neighborFinset, RootedBinaryTree.toSimpleGraph_adj,
              TreePath.adj_right_right]
            simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
            exact ⟨fun h ↦ ⟨q, by simpa using h, rfl⟩,
              fun ⟨q', hq', hqq⟩ ↦ by cases TreePath.right.inj hqq; simpa using hq'⟩
        rw [SimpleGraph.degree, hset,
          Finset.card_image_of_injective _ (fun _ _ h ↦ TreePath.right.inj h)]
        change r.toSimpleGraph.degree p = _
        rw [ihp]
        cases r with
        | leaf x => cases p; exact absurd rfl hp
        | node r1 r2 => cases p with
          | here => exact absurd rfl hp
          | left _ => simp [TreePath.isLeaf]
          | right _ => simp [TreePath.isLeaf]

/-- Unconditional non-degenerate witness instantiating `IsGraphPartition`,
`ContractionTree.DisjointSplits`, `subContractionPath_partition`,
`combEmbeddingTree_depth_lt_mpsEmbeddingTree_depth`, `toSimpleGraph_isTree`, and `degree_eq`. -/
theorem embeddingTrees_witness :
    let part : Fin 3 → Finset (Fin 3) := fun i ↦ {i}
    let ct : ContractionTree (Fin 3) := .node (.node (.leaf {0}) (.leaf {1})) (.leaf {2})
    let hd : ℕ × List ℕ := (0, [1])
    let tl : List (ℕ × List ℕ) := [(2, [3]), (4, [5])]
    let comb := combEmbeddingTree hd tl
    IsGraphPartition part ∧
    ct.DisjointSplits ∧
    subContractionPath ct {0} = some [{1}, {2}] ∧
    (([{1}, {2}] : List (Finset (Fin 3))).Pairwise Disjoint ∧
      (∀ U ∈ ([{1}, {2}] : List (Finset (Fin 3))), Disjoint ({0} : Finset (Fin 3)) U) ∧
      ({0} ∪ ([{1}, {2}] : List (Finset (Fin 3))).foldr (· ∪ ·) ∅ = ct.verts)) ∧
    comb.depth < (mpsEmbeddingTree hd tl).depth ∧
    comb.toSimpleGraph.IsTree ∧
    ∃ u : TreePath ℕ comb, comb.toSimpleGraph.degree u = 3 := by
  intro part ct hd tl comb
  have hpart : IsGraphPartition part := by
    refine ⟨fun i ↦ Finset.singleton_nonempty i, fun i j hij ↦ ?_, fun v ↦ ⟨v, by simp [part]⟩⟩
    exact Finset.disjoint_singleton.mpr hij
  have hct : ct.DisjointSplits := by
    simp [ct, ContractionTree.DisjointSplits, Finset.disjoint_left]
  have hpath : subContractionPath ct {0} = some [{1}, {2}] := by
    have h1 : ({0, 1, 2} : Finset (Fin 3)) ≠ {0} := by decide
    have h2 : ({0, 1} : Finset (Fin 3)) ≠ {0} := by decide
    simp [ct, subContractionPath, h1, h2]
  have hsub := subContractionPath_partition ct hct {0} [{1}, {2}] hpath
  have htl_len : ∀ p ∈ tl, p.2.length + 1 = 2 := by
    intro p hp
    simp only [tl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp
  have hdepth := combEmbeddingTree_depth_lt_mpsEmbeddingTree_depth hd tl 2 le_rfl (by simp)
    (by simp [hd]) htl_len
  have hdeg : ∃ u : TreePath ℕ comb, comb.toSimpleGraph.degree u = 3 := by
    have hcomb_eq : comb =
        RootedBinaryTree.node (.node (mpsTree 0 [1]) (mpsTree 2 [3])) (mpsTree 4 [5]) := by
      simp [comb, combEmbeddingTree, spineFold, tl, hd]
    rw [hcomb_eq]
    refine ⟨.left .here, ?_⟩
    simpa [TreePath.isLeaf] using (RootedBinaryTree.node
      (.node (mpsTree 0 [1]) (mpsTree 2 [3])) (mpsTree 4 [5])).degree_eq (.left .here)
  exact ⟨hpart, hct, hpath, hsub, hdepth, comb.toSimpleGraph_isTree, hdeg⟩

end EmbeddingTrees

end Papers.arxiv_2406_09769
