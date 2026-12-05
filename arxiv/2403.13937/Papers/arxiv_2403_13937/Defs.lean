module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Helmut Prodinger, "k-non-crossing trees and edge statistics modulo k", arXiv:2403.13937v1
(2024-03-20), https://arxiv.org/abs/2403.13937v1. Original paper copyright (c) 2024 Helmut
Prodinger,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import Mathlib.Combinatorics.Enumerative.DyckWord

import Mathlib.Algebra.BigOperators.Fin

/-!
# Core Combinatorial Objects: Non-Crossing Trees, k-Butterflies, and Bounded k-Dyck Paths

Foundational definitions and structural APIs for non-crossing trees on `Fin n`, plane
`k`-butterflies and `k`-non-crossing trees, and bounded `k`-Dyck lattice paths with down-step
residue counts modulo `k`.

## Main declarations

- **Non-crossing trees**: `NoncrossingTree`, `NoncrossingTree.pos`, `NoncrossingTree.parent`,
  `NoncrossingTree.isLeftEdge`, `NoncrossingTree.isRightEdge`, `NoncrossingTree.leftEdgeCount`,
  `NoncrossingTree.rightEdgeCount`, `NoncrossingTree.leftEdgeCount_add_rightEdgeCount`,
  `NoncrossingTree.one_le_rightEdgeCount_of_two_le`, `NoncrossingTree.leftEdgeCount_le_sub_two`.
- **`k`-butterflies and `k`-non-crossing trees**: `KButterfly`, `KButterfly.numNodes`,
  `KButterfly.edgeCountOfType`, `KButterfly.sum_edgeCountOfType`, `KNoncrossingTree`,
  `KNoncrossingTree.numNodes`, `KNoncrossingTree.numEdges`, `KNoncrossingTree.edgeCountOfTypeAt`,
  `KNoncrossingTree.edgeCountOfType`, `KNoncrossingTree.sum_edgeCountOfTypeAt`, and finiteness
  instances at fixed node count.
- **Bounded `k`-Dyck paths and residue counts**: `KDyckStep`, `KDyckStep.delta`, `kDyckHeight`,
  `BoundedKDyckPath`, `BoundedKDyckPath.numDown`, `BoundedKDyckPath.empty`,
  `BoundedKDyckPath.append`, `kDyckResidue`, `kDyckResidue_add_one_add_fin`, `downCountModFrom`,
  `downCountModFrom_eq_card_filter`, `BoundedKDyckPath.downCountMod`, and
  `BoundedKDyckPath.equivDyckWord`.

## Source correspondence

- `main.tex` (`arXiv:2403.13937v1`), Sections 1–3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_13937

/-! ### 1. Non-Crossing Trees -/

/-- A non-crossing tree on vertices `0, ..., n - 1` placed in cyclic order around a circle,
rooted at `0`. -/
@[ext]
structure NoncrossingTree (n : ℕ) where
  /-- The underlying simple graph on `Fin n`. -/
  graph : SimpleGraph (Fin n)
  /-- The graph is a tree. -/
  isTree : graph.IsTree
  /-- No two edges cross in cyclic vertex order `0 < 1 < ... < n - 1`. -/
  noncrossing : ∀ ⦃a b c d : Fin n⦄, a < b → b < c → c < d → ¬(graph.Adj a c ∧ graph.Adj b d)

namespace NoncrossingTree

/-- Classical decidable equality on `NoncrossingTree n`. -/
noncomputable instance instDecidableEq (n : ℕ) : DecidableEq (NoncrossingTree n) :=
  fun _ _ ↦ by classical exact inferInstance

/-- Classical finite type structure on `NoncrossingTree n`. -/
noncomputable instance instFintype (n : ℕ) : Fintype (NoncrossingTree n) := by
  classical
  have : Finite (SimpleGraph (Fin n)) :=
    Finite.of_injective (fun G : SimpleGraph (Fin n) ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
  have : Finite (NoncrossingTree n) :=
    Finite.of_injective NoncrossingTree.graph fun _ _ h ↦ NoncrossingTree.ext h
  exact Fintype.ofFinite (NoncrossingTree n)

/-- There are no non-crossing trees on `0` vertices. -/
instance instIsEmptyZero : IsEmpty (NoncrossingTree 0) :=
  ⟨fun T ↦ T.isTree.connected.nonempty.elim Fin.elim0⟩

/-- Every non-crossing tree has at least one vertex. -/
theorem pos {n : ℕ} (T : NoncrossingTree n) : 0 < n :=
  T.isTree.connected.nonempty.elim fun v ↦ v.pos

section Rooted

variable {n : ℕ} [NeZero n]

/-- The parent of vertex `v` in `T` when rooted at `0`. -/
noncomputable def parent (T : NoncrossingTree n) (v : Fin n) : Fin n :=
  T.isTree.rootParent 0 v

/-- Definitional unfolding of `NoncrossingTree.parent`. -/
theorem parent_def (T : NoncrossingTree n) (v : Fin n) :
    T.parent v = T.isTree.rootParent 0 v := rfl

@[simp] theorem parent_zero (T : NoncrossingTree n) : T.parent 0 = 0 :=
  T.isTree.rootParent_self 0

/-- Every non-root vertex is adjacent to its parent. -/
theorem adj_parent_of_ne_zero (T : NoncrossingTree n) {v : Fin n} (hv : v ≠ 0) :
    T.graph.Adj v (T.parent v) :=
  T.isTree.adj_rootParent_of_ne hv

/-- Every non-root vertex is distinct from its parent. -/
theorem parent_ne_self_of_ne_zero (T : NoncrossingTree n) {v : Fin n} (hv : v ≠ 0) :
    T.parent v ≠ v :=
  (T.adj_parent_of_ne_zero hv).ne'

/-- Predicate saying the edge from non-root `v` to its parent is a left edge (`v < T.parent v`). -/
def isLeftEdge (T : NoncrossingTree n) (v : Fin n) : Prop :=
  v ≠ 0 ∧ v < T.parent v

/-- Definitional characterization of `NoncrossingTree.isLeftEdge`. -/
theorem isLeftEdge_def (T : NoncrossingTree n) (v : Fin n) :
    T.isLeftEdge v ↔ v ≠ 0 ∧ v < T.parent v := Iff.rfl

@[simp] theorem isLeftEdge_iff (T : NoncrossingTree n) (v : Fin n) :
    T.isLeftEdge v ↔ v ≠ 0 ∧ v < T.parent v := Iff.rfl

/-- Predicate saying the edge from non-root `v` to its parent is a right edge (`T.parent v < v`). -/
def isRightEdge (T : NoncrossingTree n) (v : Fin n) : Prop :=
  v ≠ 0 ∧ T.parent v < v

/-- Definitional characterization of `NoncrossingTree.isRightEdge`. -/
theorem isRightEdge_def (T : NoncrossingTree n) (v : Fin n) :
    T.isRightEdge v ↔ v ≠ 0 ∧ T.parent v < v := Iff.rfl

@[simp] theorem isRightEdge_iff (T : NoncrossingTree n) (v : Fin n) :
    T.isRightEdge v ↔ v ≠ 0 ∧ T.parent v < v := Iff.rfl

/-- The number of left edges in `T`. -/
noncomputable def leftEdgeCount (T : NoncrossingTree n) : ℕ := by
  classical exact (Finset.univ.filter fun v ↦ T.isLeftEdge v).card

/-- Card-filter characterization of `NoncrossingTree.leftEdgeCount`. -/
theorem leftEdgeCount_eq_card_filter (T : NoncrossingTree n) [DecidablePred T.isLeftEdge] :
    T.leftEdgeCount = (Finset.univ.filter fun v ↦ T.isLeftEdge v).card := by
  classical simp [leftEdgeCount]

/-- The number of right edges in `T`. -/
noncomputable def rightEdgeCount (T : NoncrossingTree n) : ℕ := by
  classical exact (Finset.univ.filter fun v ↦ T.isRightEdge v).card

/-- Card-filter characterization of `NoncrossingTree.rightEdgeCount`. -/
theorem rightEdgeCount_eq_card_filter (T : NoncrossingTree n) [DecidablePred T.isRightEdge] :
    T.rightEdgeCount = (Finset.univ.filter fun v ↦ T.isRightEdge v).card := by
  classical simp [rightEdgeCount]

/-- Every non-root vertex induces either a left edge or a right edge. -/
theorem isLeftEdge_or_isRightEdge (T : NoncrossingTree n) {v : Fin n} (hv : v ≠ 0) :
    T.isLeftEdge v ∨ T.isRightEdge v := by
  rcases lt_trichotomy v (T.parent v) with hlt | heq | hgt
  · exact Or.inl ⟨hv, hlt⟩
  · exact absurd heq.symm (T.parent_ne_self_of_ne_zero hv)
  · exact Or.inr ⟨hv, hgt⟩

/-- No vertex can induce both a left edge and a right edge. -/
theorem not_isLeftEdge_and_isRightEdge (T : NoncrossingTree n) (v : Fin n) :
    ¬(T.isLeftEdge v ∧ T.isRightEdge v) := by
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact lt_asymm h1 h2

/-- Any vertex adjacent to the root `0` has parent `0`. -/
theorem parent_eq_zero_of_adj_zero (T : NoncrossingTree n) {v : Fin n} (hadj : T.graph.Adj 0 v) :
    T.parent v = 0 := by
  have hv : v ≠ 0 := hadj.ne'
  rw [parent_def, T.isTree.rootParent_eq_iff]
  refine Or.inr ⟨hv, hadj.symm, ?_⟩
  rw [SimpleGraph.dist_self]
  refine Nat.pos_iff_ne_zero.mpr fun h0 ↦ ?_
  rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with rfl | hnr
  · exact hv rfl
  · exact hnr (T.isTree.connected v 0)

/-- Every non-root vertex whose parent is the root `0` forms a right edge. -/
theorem isRightEdge_of_parent_eq_zero (T : NoncrossingTree n) {v : Fin n}
    (hv : v ≠ 0) (hp : T.parent v = 0) : T.isRightEdge v :=
  ⟨hv, hp ▸ Fin.pos_iff_ne_zero.mpr hv⟩

/-- Every edge incident to the root `0` is a right edge. -/
theorem isRightEdge_of_adj_zero (T : NoncrossingTree n) {v : Fin n} (hadj : T.graph.Adj 0 v) :
    T.isRightEdge v :=
  T.isRightEdge_of_parent_eq_zero hadj.ne' (T.parent_eq_zero_of_adj_zero hadj)

/-- The counts of left and right edges sum to `n - 1`. -/
theorem leftEdgeCount_add_rightEdgeCount (T : NoncrossingTree n) :
    T.leftEdgeCount + T.rightEdgeCount = n - 1 := by
  classical
  let L := Finset.univ.filter fun v : Fin n ↦ T.isLeftEdge v
  let R := Finset.univ.filter fun v : Fin n ↦ T.isRightEdge v
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro v hvL hvR
    exact T.not_isLeftEdge_and_isRightEdge v
      ⟨(Finset.mem_filter.mp hvL).2, (Finset.mem_filter.mp hvR).2⟩
  have hunion : L ∪ R = Finset.univ.erase 0 := by
    ext v
    simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, ne_eq, and_true]
    exact ⟨by rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv, T.isLeftEdge_or_isRightEdge⟩
  rw [leftEdgeCount, rightEdgeCount, ← Finset.card_union_of_disjoint hdisj, hunion,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]

/-- For `2 ≤ n`, some non-root vertex has parent `0`. -/
theorem exists_parent_eq_zero_of_two_le (T : NoncrossingTree n) (hn : 2 ≤ n) :
    ∃ v : Fin n, v ≠ 0 ∧ T.parent v = 0 := by
  let u : Fin n := ⟨1, by omega⟩
  have hu : (0 : Fin n) ≠ u := fun h ↦ by have := congrArg Fin.val h; simp [u] at this
  obtain ⟨w⟩ := T.isTree.connected 0 u
  have hadj : T.graph.Adj 0 w.snd := w.adj_snd (SimpleGraph.Walk.not_nil_of_ne hu)
  exact ⟨w.snd, hadj.ne', T.parent_eq_zero_of_adj_zero hadj⟩

/-- For `2 ≤ n`, `T` has at least one right edge. -/
theorem one_le_rightEdgeCount_of_two_le (T : NoncrossingTree n) (hn : 2 ≤ n) :
    1 ≤ T.rightEdgeCount := by
  classical
  obtain ⟨v, hv, hp⟩ := T.exists_parent_eq_zero_of_two_le hn
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
    ⟨Finset.mem_univ v, T.isRightEdge_of_parent_eq_zero hv hp⟩⟩

/-- For `2 ≤ n`, `T` has at most `n - 2` left edges. -/
theorem leftEdgeCount_le_sub_two (T : NoncrossingTree n) (hn : 2 ≤ n) :
    T.leftEdgeCount ≤ n - 2 := by
  have hsum := T.leftEdgeCount_add_rightEdgeCount
  have hr := T.one_le_rightEdgeCount_of_two_le hn
  omega

end Rooted

end NoncrossingTree

/-! ### 2. `k`-Butterflies and `k`-Non-Crossing Trees -/

/-- A `k`-butterfly: a rooted ordered plane tree in which each node carries `k` ordered lists of
child `k`-butterflies, corresponding to the `k` edge types modulo `k`. -/
inductive KButterfly (k : ℕ) : Type
  | node (children : Fin k → List (KButterfly k)) : KButterfly k

namespace KButterfly

mutual

/-- Auxiliary decidable equality on `KButterfly k`. -/
def kButterflyDecEq {k : ℕ} : (a b : KButterfly k) → Decidable (a = b)
  | .node c₁, .node c₂ =>
    have : ∀ i : Fin k, Decidable (c₁ i = c₂ i) := fun i ↦ kButterflyListDecEq (c₁ i) (c₂ i)
    decidable_of_iff (∀ i, c₁ i = c₂ i)
      ⟨fun h ↦ congrArg KButterfly.node (funext h), fun h i ↦ by cases h; rfl⟩

/-- Auxiliary decidable equality on lists of `KButterfly k`. -/
def kButterflyListDecEq {k : ℕ} : (l₁ l₂ : List (KButterfly k)) → Decidable (l₁ = l₂)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by simp)
  | _ :: _, [] => isFalse (by simp)
  | x :: l₁, y :: l₂ =>
    match kButterflyDecEq x y, kButterflyListDecEq l₁ l₂ with
    | isTrue hx, isTrue hl => isTrue (by rw [hx, hl])
    | isFalse hx, _ => isFalse (by simp [hx])
    | _, isFalse hl => isFalse (by simp [hl])

end

/-- Computable decidable equality on `KButterfly k`. -/
instance instDecidableEq (k : ℕ) : DecidableEq (KButterfly k) := kButterflyDecEq

mutual

/-- Total number of nodes in a `k`-butterfly. -/
def numNodes {k : ℕ} : KButterfly k → ℕ
  | .node children => 1 + ∑ i : Fin k, sumNodesList (children i)

/-- Auxiliary sum of node counts across a list of `k`-butterflies. -/
def sumNodesList {k : ℕ} : List (KButterfly k) → ℕ
  | [] => 0
  | b :: bs => b.numNodes + sumNodesList bs

end

mutual

/-- Number of edges of type `j : Fin k` in a `k`-butterfly `b`. -/
def edgeCountOfType {k : ℕ} : KButterfly k → Fin k → ℕ
  | .node children, j => (children j).length + ∑ i : Fin k, sumEdgeList j (children i)

/-- Auxiliary sum of type-`j` edge counts across a list of `k`-butterflies. -/
def sumEdgeList {k : ℕ} (j : Fin k) : List (KButterfly k) → ℕ
  | [] => 0
  | b :: bs => b.edgeCountOfType j + sumEdgeList j bs

end

@[simp] theorem numNodes_node {k : ℕ} (children : Fin k → List (KButterfly k)) :
    (KButterfly.node children).numNodes =
      1 + ∑ i : Fin k, ((children i).map numNodes).sum := by
  have hsum : ∀ l : List (KButterfly k), sumNodesList l = (l.map numNodes).sum :=
    fun l ↦ by induction l with | nil => rfl | cons b bs ih => simp [sumNodesList, ih]
  rw [numNodes]; simp_rw [hsum]

/-- Every `k`-butterfly has at least one node. -/
theorem numNodes_pos {k : ℕ} (b : KButterfly k) : 1 ≤ b.numNodes := by
  cases b with | node children => rw [numNodes_node]; omega

/-- Every child of a `k`-butterfly has strictly fewer nodes than its parent. -/
theorem numNodes_child_lt {k : ℕ} (children : Fin k → List (KButterfly k))
    {i : Fin k} {c : KButterfly k} (hc : c ∈ children i) :
    c.numNodes < (KButterfly.node children).numNodes := by
  have hmem : c.numNodes ≤ ((children i).map numNodes).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have hsum : ((children i).map numNodes).sum ≤
      ∑ j : Fin k, ((children j).map numNodes).sum :=
    Finset.single_le_sum (f := fun j ↦ ((children j).map numNodes).sum)
      (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [numNodes_node]; omega

@[simp] theorem edgeCountOfType_node {k : ℕ} (children : Fin k → List (KButterfly k)) (j : Fin k) :
    (KButterfly.node children).edgeCountOfType j =
      (children j).length + ∑ i : Fin k, ((children i).map fun c ↦ c.edgeCountOfType j).sum := by
  have hsum : ∀ l : List (KButterfly k),
      sumEdgeList j l = (l.map fun c ↦ c.edgeCountOfType j).sum := fun l ↦ by
    induction l with | nil => rfl | cons b bs ih => simp [sumEdgeList, ih]
  rw [edgeCountOfType]; simp_rw [hsum]

private lemma sum_map_numNodes_eq {k : ℕ} (l : List (KButterfly k))
    (ih : ∀ c ∈ l, ∑ j : Fin k, c.edgeCountOfType j = c.numNodes - 1) :
    l.length + (l.map fun c ↦ ∑ j : Fin k, c.edgeCountOfType j).sum =
      (l.map numNodes).sum := by
  induction l with
  | nil => simp
  | cons c cs hcs =>
    have hc := ih c List.mem_cons_self
    have hrest := hcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)
    have hpos := c.numNodes_pos
    simp only [List.length_cons, List.map_cons, List.sum_cons, hc]; omega

/-- The edge counts over all `k` types sum to `b.numNodes - 1`. -/
theorem sum_edgeCountOfType {k : ℕ} (b : KButterfly k) :
    ∑ j : Fin k, b.edgeCountOfType j = b.numNodes - 1 := by
  induction b using KButterfly.rec (motive_2 := fun l ↦
      ∀ c ∈ l, ∑ j : Fin k, c.edgeCountOfType j = c.numNodes - 1) with
  | node children ih =>
    simp only [edgeCountOfType_node, numNodes_node, Nat.add_sub_cancel_left]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have hinner : ∀ i : Fin k,
        ∑ j : Fin k, ((children i).map fun c ↦ c.edgeCountOfType j).sum =
          ((children i).map fun c ↦ ∑ j : Fin k, c.edgeCountOfType j).sum := by
      intro i; induction (children i) with
      | nil => simp | cons c cs hcs => simp [Finset.sum_add_distrib, hcs]
    simp_rw [hinner, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ sum_map_numNodes_eq (children i) (ih i)
  | nil => contradiction
  | cons c cs ihc ihcs =>
    rcases List.mem_cons.mp ‹_› with rfl | hmem
    · exact ihc
    · exact ihcs _ hmem

private lemma length_le_sum_numNodes {k : ℕ} (l : List (KButterfly k)) :
    l.length ≤ (l.map numNodes).sum := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    have hpos := c.numNodes_pos
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private lemma children_length_le_numNodes_sub_one {k : ℕ}
    (children : Fin k → List (KButterfly k)) (i : Fin k) :
    (children i).length ≤ (KButterfly.node children).numNodes - 1 := by
  rw [numNodes_node, Nat.add_sub_cancel_left]
  exact (length_le_sum_numNodes (children i)).trans
    (Finset.single_le_sum (f := fun j ↦ ((children j).map numNodes).sum)
      (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i))

private lemma boundedCode_injective (k n : ℕ) :
    let boundedCode : { b : KButterfly k // b.numNodes ≤ n + 1 } →
        Fin k → Σ m : Fin (n + 1), Fin m.1 → { c : KButterfly k // c.numNodes ≤ n } :=
      fun ⟨.node children, hb⟩ i ↦
        ⟨⟨(children i).length, by
            have hlen := children_length_le_numNodes_sub_one children i; omega⟩,
          fun p ↦ ⟨(children i)[p.1], by
            have hlt := numNodes_child_lt children (List.getElem_mem p.isLt); omega⟩⟩
    Function.Injective boundedCode := by
  intro boundedCode
  let decode : (Fin k → Σ m : Fin (n + 1), Fin m.1 → { c : KButterfly k // c.numNodes ≤ n }) →
      KButterfly k := fun f ↦ .node fun i ↦ List.ofFn fun p ↦ (f i).2 p |>.1
  have hdec : ∀ b : { b : KButterfly k // b.numNodes ≤ n + 1 }, decode (boundedCode b) = b.1 := by
    rintro ⟨⟨children⟩, hb⟩
    simp only [decode, boundedCode]; congr 1; ext i; simp [List.ofFn_getElem]
  intro b₁ b₂ heq
  exact Subtype.ext ((hdec b₁).symm.trans ((congrArg decode heq).trans (hdec b₂)))

/-- There are finitely many `k`-butterflies with at most `n` nodes. -/
instance instFiniteNumNodesLe (k n : ℕ) : Finite { b : KButterfly k // b.numNodes ≤ n } := by
  induction n with
  | zero =>
    have : IsEmpty { b : KButterfly k // b.numNodes ≤ 0 } :=
      ⟨fun b ↦ by have := b.1.numNodes_pos; have := b.2; omega⟩
    infer_instance
  | succ n ih =>
    have := ih
    exact Finite.of_injective _ (boundedCode_injective k n)

/-- There are finitely many `k`-butterflies with exactly `n` nodes. -/
instance instFiniteNumNodesEq (k n : ℕ) : Finite { b : KButterfly k // b.numNodes = n } :=
  Finite.of_injective (fun b ↦ (⟨b.1, b.2.le⟩ : { b : KButterfly k // b.numNodes ≤ n }))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : { b : KButterfly k // b.numNodes ≤ n } → _) h)

/-- Classical `Fintype` instance on `k`-butterflies with `n` nodes. -/
noncomputable instance instFintypeNumNodesEq (k n : ℕ) :
    Fintype { b : KButterfly k // b.numNodes = n } :=
  Fintype.ofFinite _

end KButterfly

/-- A `k`-non-crossing tree: a root vertex together with a list of child `k`-butterflies
emanating from the root. -/
@[ext]
structure KNoncrossingTree (k : ℕ) where
  /-- The ordered list of child `k`-butterflies attached to the root. -/
  rootChildren : List (KButterfly k)
  deriving DecidableEq

namespace KNoncrossingTree

/-- Total number of nodes in a `k`-non-crossing tree. -/
def numNodes {k : ℕ} (t : KNoncrossingTree k) : ℕ :=
  1 + (t.rootChildren.map KButterfly.numNodes).sum

/-- Definitional unfolding of `KNoncrossingTree.numNodes`. -/
theorem numNodes_def {k : ℕ} (t : KNoncrossingTree k) :
    t.numNodes = 1 + (t.rootChildren.map KButterfly.numNodes).sum := rfl

/-- Every `k`-non-crossing tree has at least one node. -/
theorem numNodes_pos {k : ℕ} (t : KNoncrossingTree k) : 1 ≤ t.numNodes := by
  rw [numNodes_def]; omega

/-- Total number of edges in a `k`-non-crossing tree. -/
def numEdges {k : ℕ} (t : KNoncrossingTree k) : ℕ :=
  (t.rootChildren.map KButterfly.numNodes).sum

/-- Definitional unfolding of `KNoncrossingTree.numEdges`. -/
theorem numEdges_def {k : ℕ} (t : KNoncrossingTree k) :
    t.numEdges = (t.rootChildren.map KButterfly.numNodes).sum := rfl

/-- A `k`-non-crossing tree has one fewer edge than node. -/
theorem numEdges_add_one {k : ℕ} (t : KNoncrossingTree k) : t.numEdges + 1 = t.numNodes := by
  rw [numEdges_def, numNodes_def, add_comm]

/-- Edge count of type `j` when all edges incident to the root are assigned type `rootSlot`. -/
def edgeCountOfTypeAt {k : ℕ} (t : KNoncrossingTree k) (rootSlot j : Fin k) : ℕ :=
  (if j = rootSlot then t.rootChildren.length else 0) +
    (t.rootChildren.map fun b ↦ b.edgeCountOfType j).sum

/-- Definitional unfolding of `KNoncrossingTree.edgeCountOfTypeAt`. -/
theorem edgeCountOfTypeAt_def {k : ℕ} (t : KNoncrossingTree k) (rootSlot j : Fin k) :
    t.edgeCountOfTypeAt rootSlot j =
      (if j = rootSlot then t.rootChildren.length else 0) +
        (t.rootChildren.map fun b ↦ b.edgeCountOfType j).sum := rfl

/-- Canonical edge count of type `j` with root edges assigned type `k - 1`. -/
def edgeCountOfType {k : ℕ} [NeZero k] (t : KNoncrossingTree k) (j : Fin k) : ℕ :=
  t.edgeCountOfTypeAt ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩ j

/-- Definitional unfolding of `KNoncrossingTree.edgeCountOfType`. -/
theorem edgeCountOfType_def {k : ℕ} [NeZero k] (t : KNoncrossingTree k) (j : Fin k) :
    t.edgeCountOfType j =
      t.edgeCountOfTypeAt ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩ j := rfl

private lemma sum_edgeCountOfType_list {k : ℕ} (l : List (KButterfly k)) :
    ∑ j : Fin k, (l.map fun b ↦ b.edgeCountOfType j).sum =
      (l.map fun b ↦ b.numNodes - 1).sum := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib,
      KButterfly.sum_edgeCountOfType, ih]

private lemma length_add_sum_numNodes_sub_one {k : ℕ} (l : List (KButterfly k)) :
    l.length + (l.map fun b ↦ b.numNodes - 1).sum = (l.map KButterfly.numNodes).sum := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    have hpos := b.numNodes_pos
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- The edge counts over all `k` types with root slot `rootSlot` sum to `t.numEdges`. -/
theorem sum_edgeCountOfTypeAt {k : ℕ} (t : KNoncrossingTree k) (rootSlot : Fin k) :
    ∑ j : Fin k, t.edgeCountOfTypeAt rootSlot j = t.numEdges := by
  simp only [edgeCountOfTypeAt_def, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ rootSlot (fun _ ↦ t.rootChildren.length),
    Finset.mem_univ, ↓reduceIte, sum_edgeCountOfType_list, length_add_sum_numNodes_sub_one,
    numEdges_def]

/-- The canonical edge counts over all `k` types sum to `t.numEdges`. -/
theorem sum_edgeCountOfType {k : ℕ} [NeZero k] (t : KNoncrossingTree k) :
    ∑ j : Fin k, t.edgeCountOfType j = t.numEdges :=
  t.sum_edgeCountOfTypeAt ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩

private lemma length_le_sum_numNodes_list {k : ℕ} (l : List (KButterfly k)) :
    l.length ≤ (l.map KButterfly.numNodes).sum := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    have hpos := b.numNodes_pos
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem treeCode_injective (k n : ℕ) :
    let treeCode : { t : KNoncrossingTree k // t.numNodes = n } →
        Σ m : Fin (n + 1), Fin m.1 → { b : KButterfly k // b.numNodes ≤ n } :=
      fun ⟨t, ht⟩ ↦
        ⟨⟨t.rootChildren.length, by
            have hlen := length_le_sum_numNodes_list t.rootChildren
            have hnodes : t.numNodes = 1 + (t.rootChildren.map KButterfly.numNodes).sum := rfl
            omega⟩,
          fun p ↦ ⟨t.rootChildren[p.1], by
            have hmem :
                t.rootChildren[p.1].numNodes ≤ (t.rootChildren.map KButterfly.numNodes).sum :=
              List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem p.isLt, rfl⟩)
            have hnodes : t.numNodes = 1 + (t.rootChildren.map KButterfly.numNodes).sum := rfl
            omega⟩⟩
    Function.Injective treeCode := by
  intro treeCode
  let decode : (Σ m : Fin (n + 1), Fin m.1 → { b : KButterfly k // b.numNodes ≤ n }) →
      KNoncrossingTree k := fun x ↦ ⟨List.ofFn fun p ↦ (x.2 p).1⟩
  have hdec : ∀ t : { t : KNoncrossingTree k // t.numNodes = n }, decode (treeCode t) = t.1 := by
    rintro ⟨⟨rc⟩, ht⟩; simp [decode, treeCode, List.ofFn_getElem]
  intro t₁ t₂ heq
  exact Subtype.ext ((hdec t₁).symm.trans ((congrArg decode heq).trans (hdec t₂)))

/-- There are finitely many `k`-non-crossing trees with `n` nodes. -/
instance instFiniteNumNodesEq (k n : ℕ) : Finite { t : KNoncrossingTree k // t.numNodes = n } :=
  Finite.of_injective _ (treeCode_injective k n)

/-- Classical `Fintype` instance on `k`-non-crossing trees with `n` nodes. -/
noncomputable instance instFintypeNumNodesEq (k n : ℕ) :
    Fintype { t : KNoncrossingTree k // t.numNodes = n } :=
  Fintype.ofFinite _

end KNoncrossingTree

/-! ### 3. Bounded `k`-Dyck Paths and Down-Step Residue Counts -/

/-- An elementary step of a `k`-Dyck lattice path: up `(1, 1)` or down `(1, -k)`. -/
inductive KDyckStep : Type
  | U : KDyckStep
  | D : KDyckStep
  deriving Inhabited, DecidableEq

namespace KDyckStep

/-- Explicit `Fintype` instance on `KDyckStep`. -/
instance instFintype : Fintype KDyckStep where
  elems := {.U, .D}
  complete s := by cases s <;> simp

/-- Every `KDyckStep` is either `U` or `D`. -/
theorem dichotomy (s : KDyckStep) : s = .U ∨ s = .D := by cases s <;> tauto

/-- Vertical displacement of a `KDyckStep` for parameter `k`. -/
def delta (k : ℕ) : KDyckStep → ℤ
  | .U => 1
  | .D => -(k : ℤ)

@[simp] theorem delta_U (k : ℕ) : KDyckStep.delta k .U = 1 := rfl
@[simp] theorem delta_D (k : ℕ) : KDyckStep.delta k .D = -(k : ℤ) := rfl

/-- Conversion from `KDyckStep` to Mathlib's `DyckStep`. -/
def toDyckStep : KDyckStep → DyckStep
  | .U => .U
  | .D => .D

/-- Conversion from Mathlib's `DyckStep` to `KDyckStep`. -/
def ofDyckStep : DyckStep → KDyckStep
  | .U => .U
  | .D => .D

@[simp] theorem ofDyckStep_toDyckStep (s : KDyckStep) : ofDyckStep (toDyckStep s) = s := by
  cases s <;> rfl

@[simp] theorem toDyckStep_ofDyckStep (s : DyckStep) : toDyckStep (ofDyckStep s) = s := by
  cases s <;> rfl

/-- `KDyckStep.toDyckStep` is injective. -/
theorem toDyckStep_injective : Function.Injective toDyckStep :=
  Function.LeftInverse.injective ofDyckStep_toDyckStep

/-- `KDyckStep.ofDyckStep` is injective. -/
theorem ofDyckStep_injective : Function.Injective ofDyckStep :=
  Function.LeftInverse.injective toDyckStep_ofDyckStep

end KDyckStep

/-- Net height change of a list of `KDyckStep`s for parameter `k`. -/
def kDyckHeight (k : ℕ) (l : List KDyckStep) : ℤ :=
  (l.map (KDyckStep.delta k)).sum

/-- Definitional unfolding of `kDyckHeight`. -/
theorem kDyckHeight_def (k : ℕ) (l : List KDyckStep) :
    kDyckHeight k l = (l.map (KDyckStep.delta k)).sum := rfl

@[simp] theorem kDyckHeight_nil (k : ℕ) : kDyckHeight k [] = 0 := rfl

@[simp] theorem kDyckHeight_cons (k : ℕ) (s : KDyckStep) (l : List KDyckStep) :
    kDyckHeight k (s :: l) = s.delta k + kDyckHeight k l := rfl

@[simp] theorem kDyckHeight_append (k : ℕ) (l₁ l₂ : List KDyckStep) :
    kDyckHeight k (l₁ ++ l₂) = kDyckHeight k l₁ + kDyckHeight k l₂ := by
  simp [kDyckHeight]

/-- Express `kDyckHeight` in terms of `U` and `D` counts. -/
theorem kDyckHeight_eq_sub (k : ℕ) (l : List KDyckStep) :
    kDyckHeight k l = (l.count .U : ℤ) - (k : ℤ) * (l.count .D : ℤ) := by
  induction l with
  | nil => simp
  | cons s l ih =>
    cases s with
    | U =>
      simp only [kDyckHeight_cons, KDyckStep.delta_U, List.count_cons_self,
        List.count_cons_of_ne (by decide : KDyckStep.U ≠ .D), ih]
      push_cast; ring
    | D =>
      simp only [kDyckHeight_cons, KDyckStep.delta_D, List.count_cons_self,
        List.count_cons_of_ne (by decide : KDyckStep.D ≠ .U), ih]
      push_cast; ring

/-- A `k`-Dyck path bounded below by `-t`: a list of `U` `(1, 1)` and `D` `(1, -k)` steps
starting and ending at height `0` with all prefix heights at least `-(t : ℤ)`. -/
@[ext]
structure BoundedKDyckPath (k t : ℕ) where
  /-- The sequence of lattice steps. -/
  toList : List KDyckStep
  /-- Total balance: the number of `U` steps is `k` times the number of `D` steps. -/
  count_U_eq : toList.count .U = k * toList.count .D
  /-- Lower boundary condition: every prefix has height at least `-(t : ℤ)`. -/
  prefix_ge : ∀ i, -(t : ℤ) ≤ kDyckHeight k (toList.take i)
  deriving DecidableEq

namespace BoundedKDyckPath

/-- Number of down-steps in a bounded `k`-Dyck path. -/
def numDown {k t : ℕ} (p : BoundedKDyckPath k t) : ℕ :=
  p.toList.count .D

/-- Definitional unfolding of `BoundedKDyckPath.numDown`. -/
theorem numDown_def {k t : ℕ} (p : BoundedKDyckPath k t) :
    p.numDown = p.toList.count .D := rfl

private lemma list_length_eq_count_U_add_count_D (l : List KDyckStep) :
    l.length = l.count .U + l.count .D := by
  induction l with
  | nil => simp
  | cons s l ih => cases s <;> simp [ih] <;> omega

/-- Total step length of `p` equals `(k + 1) * p.numDown`. -/
theorem length_eq {k t : ℕ} (p : BoundedKDyckPath k t) :
    p.toList.length = (k + 1) * p.numDown := by
  rw [list_length_eq_count_U_add_count_D, p.count_U_eq, numDown_def]; ring

/-- A bounded `k`-Dyck path ends at height `0`. -/
theorem height_eq_zero {k t : ℕ} (p : BoundedKDyckPath k t) :
    kDyckHeight k p.toList = 0 := by
  rw [kDyckHeight_eq_sub, p.count_U_eq]; push_cast; ring

/-- The empty bounded `k`-Dyck path. -/
def empty {k t : ℕ} : BoundedKDyckPath k t where
  toList := []
  count_U_eq := rfl
  prefix_ge _ := by simp

@[simp] theorem toList_empty {k t : ℕ} : (empty (k := k) (t := t)).toList = [] := rfl
@[simp] theorem numDown_empty {k t : ℕ} : (empty (k := k) (t := t)).numDown = 0 := rfl

/-- Concatenation of two bounded `k`-Dyck paths. -/
def append {k t : ℕ} (p q : BoundedKDyckPath k t) : BoundedKDyckPath k t where
  toList := p.toList ++ q.toList
  count_U_eq := by simp [List.count_append, p.count_U_eq, q.count_U_eq, mul_add]
  prefix_ge i := by
    rw [List.take_append, kDyckHeight_append]
    by_cases hi : i ≤ p.toList.length
    · rw [Nat.sub_eq_zero_of_le hi, List.take_zero, kDyckHeight_nil, add_zero]
      exact p.prefix_ge i
    · rw [List.take_of_length_le (Nat.le_of_not_ge hi), p.height_eq_zero, zero_add]
      exact q.prefix_ge (i - p.toList.length)

@[simp] theorem toList_append {k t : ℕ} (p q : BoundedKDyckPath k t) :
    (p.append q).toList = p.toList ++ q.toList := rfl

@[simp] theorem numDown_append {k t : ℕ} (p q : BoundedKDyckPath k t) :
    (p.append q).numDown = p.numDown + q.numDown := by
  simp [numDown, append, List.count_append]

end BoundedKDyckPath

/-- Modulo-`k` residue index in `Fin k` associated to a landing height `h : ℤ`, sending `1 mod k`
to `0`, ..., and `0 mod k` to `k - 1`. -/
def kDyckResidue (k : ℕ) [NeZero k] (h : ℤ) : Fin k :=
  ⟨((h - 1).emod k).toNat, by
    have hk : (0 : ℤ) < k := Int.natCast_pos.mpr (NeZero.pos k)
    have hlt : (h - 1).emod k < k := Int.emod_lt_of_pos _ hk
    omega⟩

private lemma kDyckResidue_val_eq (k : ℕ) [NeZero k] (h : ℤ) :
    (kDyckResidue k h).1 = ((h - 1) % (k : ℤ)).toNat := rfl

@[simp] theorem kDyckResidue_zero (k : ℕ) [NeZero k] :
    kDyckResidue k 0 = ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩ := by
  ext
  have hkpos : 0 < k := NeZero.pos k
  rw [kDyckResidue_val_eq, zero_sub]
  have heq : (-1 : ℤ) = ((k - 1 : ℕ) : ℤ) + (-1 : ℤ) * k := by have : 1 ≤ k := hkpos; omega
  rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by omega)]
  exact Int.toNat_natCast (k - 1)

@[simp] theorem kDyckResidue_neg_nat (k : ℕ) [NeZero k] {s : ℕ} (hs : s < k) :
    kDyckResidue k (-(s : ℤ)) = ⟨k - 1 - s, by omega⟩ := by
  ext
  rw [kDyckResidue_val_eq]
  have heq : -(s : ℤ) - 1 = ((k - 1 - s : ℕ) : ℤ) + (-1 : ℤ) * k := by omega
  rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by omega)]
  exact Int.toNat_natCast (k - 1 - s)

@[simp] theorem kDyckResidue_add_natMul (k : ℕ) [NeZero k] (h : ℤ) (m : ℕ) :
    kDyckResidue k (h + (m : ℤ) * k) = kDyckResidue k h := by
  ext; simp only [kDyckResidue_val_eq]
  rw [show h + (m : ℤ) * k - 1 = (h - 1) + (m : ℤ) * k by ring, Int.add_mul_emod_self_right]

@[simp] theorem kDyckResidue_sub_natMul (k : ℕ) [NeZero k] (h : ℤ) (m : ℕ) :
    kDyckResidue k (h - (m : ℤ) * k) = kDyckResidue k h := by
  ext; simp only [kDyckResidue_val_eq]
  rw [show h - (m : ℤ) * k - 1 = (h - 1) + (-(m : ℤ)) * k by ring, Int.add_mul_emod_self_right]

@[simp] theorem kDyckResidue_add_k (k : ℕ) [NeZero k] (h : ℤ) :
    kDyckResidue k (h + k) = kDyckResidue k h := by
  simpa using kDyckResidue_add_natMul k h 1

@[simp] theorem kDyckResidue_sub_k (k : ℕ) [NeZero k] (h : ℤ) :
    kDyckResidue k (h - k) = kDyckResidue k h := by
  simpa using kDyckResidue_sub_natMul k h 1

/-- Shift lemma connecting `kDyckResidue k (h + (j.1 + 1))` to `Fin k` addition. -/
theorem kDyckResidue_add_one_add_fin (k : ℕ) [NeZero k] (h : ℤ) (j : Fin k) :
    kDyckResidue k (h + (j.1 + 1 : ℕ)) =
      (⟨(h.emod k).toNat, by
        have hk : (0 : ℤ) < k := Int.natCast_pos.mpr (NeZero.pos k)
        have hlt : h.emod k < k := Int.emod_lt_of_pos h hk
        omega⟩ : Fin k) + j := by
  ext
  have hkpos : 0 < k := NeZero.pos k
  have hk : (0 : ℤ) < k := Int.natCast_pos.mpr hkpos
  have h0 : 0 ≤ h.emod k := Int.emod_nonneg h hk.ne'
  rw [kDyckResidue_val_eq, Fin.val_add]
  dsimp only
  rw [show h + ((j.1 + 1 : ℕ) : ℤ) - 1 = h + (j.1 : ℤ) by push_cast; ring]
  have hmod_nonneg : 0 ≤ (h + (j.1 : ℤ)) % (k : ℤ) := Int.emod_nonneg _ hk.ne'
  have hcast : (((((h.emod k).toNat + j.1) % k : ℕ) : ℤ)) = (h + (j.1 : ℤ)) % (k : ℤ) := by
    rw [Int.natCast_emod, Nat.cast_add, show ((h.emod k).toNat : ℤ) = h % (k : ℤ) from
      Int.toNat_of_nonneg h0, Int.emod_add_emod]
  exact Int.ofNat.inj ((Int.toNat_of_nonneg hmod_nonneg).trans hcast.symm)

/-- Number of down-steps in `l` whose landing height (starting from `h`) has residue `r : Fin k`. -/
def downCountModFrom (k : ℕ) [NeZero k] : ℤ → List KDyckStep → Fin k → ℕ
  | _, [], _ => 0
  | h, .U :: l, r => downCountModFrom k (h + 1) l r
  | h, .D :: l, r =>
    (if kDyckResidue k (h - k) = r then 1 else 0) + downCountModFrom k (h - k) l r

@[simp] theorem downCountModFrom_nil (k : ℕ) [NeZero k] (h : ℤ) (r : Fin k) :
    downCountModFrom k h [] r = 0 := rfl

@[simp] theorem downCountModFrom_cons_U (k : ℕ) [NeZero k] (h : ℤ) (l : List KDyckStep)
    (r : Fin k) :
    downCountModFrom k h (.U :: l) r = downCountModFrom k (h + 1) l r := rfl

@[simp] theorem downCountModFrom_cons_D (k : ℕ) [NeZero k] (h : ℤ) (l : List KDyckStep)
    (r : Fin k) :
    downCountModFrom k h (.D :: l) r =
      (if kDyckResidue k h = r then 1 else 0) + downCountModFrom k (h - k) l r := by
  simp [downCountModFrom]

/-- Decomposition of `downCountModFrom` over list concatenation. -/
theorem downCountModFrom_append (k : ℕ) [NeZero k] (h : ℤ) (l₁ l₂ : List KDyckStep) (r : Fin k) :
    downCountModFrom k h (l₁ ++ l₂) r =
      downCountModFrom k h l₁ r + downCountModFrom k (h + kDyckHeight k l₁) l₂ r := by
  induction l₁ generalizing h with
  | nil => simp
  | cons s l₁ ih =>
    cases s with
    | U =>
      simp only [List.cons_append, downCountModFrom_cons_U, kDyckHeight_cons,
        KDyckStep.delta_U, ih]; ring_nf
    | D =>
      simp only [List.cons_append, downCountModFrom_cons_D, kDyckHeight_cons,
        KDyckStep.delta_D, ih, add_assoc]; ring_nf

@[simp] theorem downCountModFrom_add_natMul (k : ℕ) [NeZero k] (h : ℤ) (m : ℕ)
    (l : List KDyckStep) (r : Fin k) :
    downCountModFrom k (h + (m : ℤ) * k) l r = downCountModFrom k h l r := by
  induction l generalizing h with
  | nil => simp
  | cons s l ih =>
    cases s with
    | U =>
      simp only [downCountModFrom_cons_U]
      rw [show h + (m : ℤ) * k + 1 = (h + 1) + (m : ℤ) * k by ring, ih]
    | D =>
      simp only [downCountModFrom_cons_D, kDyckResidue_add_natMul]
      rw [show h + (m : ℤ) * k - k = (h - k) + (m : ℤ) * k by ring, ih]

/-- Subtracting `m * k` from the starting height does not change `downCountModFrom`. -/
theorem downCountModFrom_sub_natMul (k : ℕ) [NeZero k] (h : ℤ) (m : ℕ)
    (l : List KDyckStep) (r : Fin k) :
    downCountModFrom k (h - (m : ℤ) * k) l r = downCountModFrom k h l r := by
  have := downCountModFrom_add_natMul k (h - (m : ℤ) * k) m l r
  simpa using this.symm

/-- Summing `downCountModFrom` over all residues `r : Fin k` gives the total number of `D` steps. -/
theorem sum_downCountModFrom (k : ℕ) [NeZero k] (h : ℤ) (l : List KDyckStep) :
    ∑ r : Fin k, downCountModFrom k h l r = l.count .D := by
  induction l generalizing h with
  | nil => simp
  | cons s l ih =>
    cases s with
    | U => simp [ih]
    | D =>
      simp only [downCountModFrom_cons_D, Finset.sum_add_distrib,
        Finset.sum_ite_eq Finset.univ (kDyckResidue k h) (fun _ ↦ 1), Finset.mem_univ, ↓reduceIte,
        ih, List.count_cons_self]
      omega

/-- Characterization of `downCountModFrom` as the number of indices of `D` steps landing in residue
`r : Fin k`. -/
theorem downCountModFrom_eq_card_filter (k : ℕ) [NeZero k] (h : ℤ) (l : List KDyckStep)
    (r : Fin k) :
    downCountModFrom k h l r =
      (Finset.univ.filter fun i : Fin l.length ↦
        l[i] = .D ∧ kDyckResidue k (h + kDyckHeight k (l.take (i.1 + 1))) = r).card := by
  induction l generalizing h with
  | nil => simp
  | cons s l ih =>
    rw [Finset.card_filter]
    change _ = ∑ i : Fin (l.length + 1),
      if (s :: l)[i.1] = .D ∧ kDyckResidue k (h + kDyckHeight k ((s :: l).take (i.1 + 1))) = r
      then 1 else 0
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, List.take_succ_cons, List.take_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    cases s with
    | U =>
      simp only [reduceCtorEq, false_and, ↓reduceIte, zero_add, downCountModFrom_cons_U,
        kDyckHeight_cons, KDyckStep.delta_U]
      rw [ih (h + 1), Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hadd : h + (1 + kDyckHeight k (l.take (i.1 + 1))) =
          h + 1 + kDyckHeight k (l.take (i.1 + 1)) := by ring
      simp_rw [hadd]
      rfl
    | D =>
      simp only [true_and, downCountModFrom_cons_D, kDyckHeight_cons, kDyckHeight_nil,
        KDyckStep.delta_D, add_zero, ← sub_eq_add_neg, kDyckResidue_sub_k]
      rw [ih (h - k), Finset.card_filter]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : h + (-(k : ℤ) + kDyckHeight k (l.take (i.1 + 1))) =
          h - k + kDyckHeight k (l.take (i.1 + 1)) := by ring
      simp_rw [hsub]
      rfl

namespace BoundedKDyckPath

/-- Number of down-steps in `p` whose landing height has residue `r : Fin k` modulo `k`. -/
def downCountMod {k t : ℕ} [NeZero k] (p : BoundedKDyckPath k t) (r : Fin k) : ℕ :=
  downCountModFrom k 0 p.toList r

/-- Definitional unfolding of `BoundedKDyckPath.downCountMod`. -/
theorem downCountMod_def {k t : ℕ} [NeZero k] (p : BoundedKDyckPath k t) (r : Fin k) :
    p.downCountMod r = downCountModFrom k 0 p.toList r := rfl

/-- Summing `p.downCountMod r` over all `r : Fin k` yields `p.numDown`. -/
theorem sum_downCountMod {k t : ℕ} [NeZero k] (p : BoundedKDyckPath k t) :
    ∑ r : Fin k, p.downCountMod r = p.numDown := by
  simp only [downCountMod_def, sum_downCountModFrom, numDown_def]

@[simp] theorem downCountMod_empty {k t : ℕ} [NeZero k] (r : Fin k) :
    (empty (k := k) (t := t)).downCountMod r = 0 := rfl

@[simp] theorem downCountMod_append {k t : ℕ} [NeZero k] (p q : BoundedKDyckPath k t) (r : Fin k) :
    (p.append q).downCountMod r = p.downCountMod r + q.downCountMod r := by
  simp only [downCountMod_def, toList_append, downCountModFrom_append, p.height_eq_zero, add_zero]

private theorem stepFn_injective (k t N : ℕ) :
    let stepFn : { p : BoundedKDyckPath k t // p.numDown = N } →
        Fin ((k + 1) * N) → KDyckStep :=
      fun p i ↦ p.1.toList[i.1]'(by rw [p.1.length_eq, p.2]; exact i.isLt)
    Function.Injective stepFn := by
  intro stepFn p q hpq
  refine Subtype.ext (BoundedKDyckPath.ext (List.ext_getElem ?_ ?_))
  · rw [p.1.length_eq, q.1.length_eq, p.2, q.2]
  · intro i hp _
    have hi : i < (k + 1) * N := by rw [← p.2, ← p.1.length_eq]; exact hp
    exact congrFun hpq ⟨i, hi⟩

/-- There are finitely many bounded `k`-Dyck paths with `N` down-steps. -/
instance instFiniteNumDownEq (k t N : ℕ) :
    Finite { p : BoundedKDyckPath k t // p.numDown = N } :=
  Finite.of_injective _ (stepFn_injective k t N)

/-- Classical `Fintype` instance on bounded `k`-Dyck paths with `N` down-steps. -/
noncomputable instance instFintypeNumDownEq (k t N : ℕ) :
    Fintype { p : BoundedKDyckPath k t // p.numDown = N } :=
  Fintype.ofFinite _

private lemma count_map_toDyckStep (l : List KDyckStep) (s : KDyckStep) :
    (l.map KDyckStep.toDyckStep).count (KDyckStep.toDyckStep s) = l.count s := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    cases a <;> cases s <;> simp [KDyckStep.toDyckStep]

private lemma count_map_ofDyckStep (l : List DyckStep) (s : DyckStep) :
    (l.map KDyckStep.ofDyckStep).count (KDyckStep.ofDyckStep s) = l.count s := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    cases a <;> cases s <;> simp [KDyckStep.ofDyckStep]

/-- Equivalence between `BoundedKDyckPath 1 0` and Mathlib's `DyckWord`. -/
def equivDyckWord : BoundedKDyckPath 1 0 ≃ DyckWord where
  toFun p :=
    { toList := p.toList.map KDyckStep.toDyckStep
      count_U_eq_count_D := by
        have hU := count_map_toDyckStep p.toList .U
        have hD := count_map_toDyckStep p.toList .D
        dsimp [KDyckStep.toDyckStep] at hU hD
        rw [hU, hD]; simpa using p.count_U_eq
      count_D_le_count_U := fun i ↦ by
        have h := p.prefix_ge i
        rw [Nat.cast_zero, neg_zero, kDyckHeight_eq_sub, Nat.cast_one, one_mul, sub_nonneg,
          Int.ofNat_le] at h
        have hU := count_map_toDyckStep (p.toList.take i) .U
        have hD := count_map_toDyckStep (p.toList.take i) .D
        dsimp [KDyckStep.toDyckStep] at hU hD
        rw [← List.map_take, hU, hD]; exact h }
  invFun w :=
    { toList := w.toList.map KDyckStep.ofDyckStep
      count_U_eq := by
        have hU := count_map_ofDyckStep w.toList .U
        have hD := count_map_ofDyckStep w.toList .D
        dsimp [KDyckStep.ofDyckStep] at hU hD
        rw [hU, hD]; simpa using w.count_U_eq_count_D
      prefix_ge := fun i ↦ by
        have h := w.count_D_le_count_U i
        rw [Nat.cast_zero, neg_zero, kDyckHeight_eq_sub, Nat.cast_one, one_mul, sub_nonneg,
          Int.ofNat_le]
        have hU := count_map_ofDyckStep (w.toList.take i) .U
        have hD := count_map_ofDyckStep (w.toList.take i) .D
        dsimp [KDyckStep.ofDyckStep] at hU hD
        rw [← List.map_take, hU, hD]; exact h }
  left_inv p := by ext1; simp [List.map_map, Function.comp_def]
  right_inv w := by rw [DyckWord.ext_iff]; simp [List.map_map, Function.comp_def]

@[simp] theorem equivDyckWord_apply_toList (p : BoundedKDyckPath 1 0) :
    (equivDyckWord p).toList = p.toList.map KDyckStep.toDyckStep := by
  simp [equivDyckWord]

@[simp] theorem equivDyckWord_symm_apply_toList (w : DyckWord) :
    (equivDyckWord.symm w).toList = w.toList.map KDyckStep.ofDyckStep := by
  simp [equivDyckWord]

end BoundedKDyckPath

end Papers.arxiv_2403_13937
