module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariana Sarkociová Remešíková, Peter
   Sarkoci, Mária Trnovská, "Length-minimizing LED Trees", arXiv:2408.11385,
   https://arxiv.org/abs/2408.11385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# General Euclidean Rooted Trees, LED Trees, Hanging Types, and S-Trees

Euclidean rooted trees `(G, R, ψ)` in `ℝⁿ`, leaves, Euclidean depth, LED (Leaves of Equal Depth)
trees, hanging-type equivalence, the recursive LED subtree property, the Euclidean S-tree
characterization, and a separation example showing not all S-trees are LED trees under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2408.11385».EuclideanRootedTree`: Euclidean rooted tree `(G, R, ψ)` in `ℝⁿ`.
- `Papers.«arxiv-2408.11385».isLeaf`, `Papers.«arxiv-2408.11385».walkEuclidLen`,
  `Papers.«arxiv-2408.11385».EuclideanRootedTree.euclidTreeDist`,
  `Papers.«arxiv-2408.11385».EuclideanRootedTree.euclideanDepth`,
  `Papers.«arxiv-2408.11385».EuclideanRootedTree.isRootedLeaf`,
  `Papers.«arxiv-2408.11385».EuclideanRootedTree.IsLEDTree`,
  `Papers.«arxiv-2408.11385».EuclideanRootedTree.IsRootedLEDTree`.
- `Papers.«arxiv-2408.11385».IsHangingEquiv`: hanging-type equivalence relation (reflexive,
  symmetric, transitive).
- `Papers.«arxiv-2408.11385».EuclideanRootedTree.IsRootedLEDTree.subtree`,
  `Papers.«arxiv-2408.11385».EuclideanRootedTree.IsLEDTree.subtree`: recursive LED subtree
  property.
- `Papers.«arxiv-2408.11385».EuclideanRootedTree.IsSTree`,
  `Papers.«arxiv-2408.11385».EuclideanRootedTree.IsLEDTree.isSTree`,
  `Papers.«arxiv-2408.11385».EuclideanRootedTree.exists_sTree_not_isLEDTree`: S-tree
  characterization and separation counterexample.

## Source correspondence

Anchored to `Length-minimizing_LED_Trees_0824.tex`
(`arXiv:2408.11385v1`, `\label{secIntroduction}`):

- `\label{secIntroduction}` (rooted trees, depth, recursive LED subtrees, S-tree
  characterization, and separation example): `EuclideanRootedTree`, `isLeaf`, `walkEuclidLen`,
  `EuclideanRootedTree.euclidTreeDist`, `EuclideanRootedTree.euclideanDepth`,
  `EuclideanRootedTree.isRootedLeaf`, `EuclideanRootedTree.IsRootedLEDTree.subtree`,
  `EuclideanRootedTree.IsLEDTree.subtree`, `EuclideanRootedTree.IsSTree`,
  `EuclideanRootedTree.IsLEDTree.isSTree`, `EuclideanRootedTree.exists_sTree_not_isLEDTree`.
- `\label{DefLEDTree}`: `EuclideanRootedTree.IsLEDTree`,
  `EuclideanRootedTree.IsRootedLEDTree`.
- `\label{defHangingType}`: `IsHangingEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2408_11385

open SimpleGraph Finset

/-! ### 1. General Euclidean Rooted Trees, LED Trees, and Hanging Types -/

section GeneralTrees

/-- A Euclidean rooted tree in `ℝⁿ`: a simple graph `G` that is a tree, a designated root `root`,
and a vertex placement `pos : V → EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure EuclideanRootedTree (V : Type*) (n : ℕ) where
  /-- Underlying simple graph. -/
  graph : SimpleGraph V
  /-- Tree property (`Connected` and `IsAcyclic`). -/
  isTree : graph.IsTree
  /-- Designated root vertex. -/
  root : V
  /-- Euclidean coordinates of the vertices in `ℝⁿ`. -/
  pos : V → EuclideanSpace ℝ (Fin n)

/-- A vertex `v` of a simple graph `G` is a degree-one leaf if it has a unique neighbor. -/
def isLeaf {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∃! w : V, G.Adj v w

/-- Definitional unfolding of `isLeaf`. -/
theorem isLeaf_def {V : Type*} (G : SimpleGraph V) (v : V) :
    isLeaf G v = (∃! w : V, G.Adj v w) := rfl

@[simp, grind =]
theorem isLeaf_iff {V : Type*} (G : SimpleGraph V) (v : V) :
    isLeaf G v ↔ ∃! w : V, G.Adj v w := Iff.rfl

theorem isLeaf_iff_degree_eq_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : isLeaf G v ↔ G.degree v = 1 := by
  classical
  rw [isLeaf_iff, ← G.card_neighborFinset_eq_degree, Finset.card_eq_one]
  constructor
  · rintro ⟨w, hw, huniq⟩
    refine ⟨w, Finset.ext fun u ↦ ?_⟩
    simp only [mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun hu ↦ huniq u hu, fun hu ↦ hu ▸ hw⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, (mem_neighborFinset G v w).1 (hw ▸ Finset.mem_singleton_self w), fun u hu ↦ ?_⟩
    have := (mem_neighborFinset G v u).2 hu
    rw [hw, Finset.mem_singleton] at this
    exact this

/-- Euclidean length of a walk in a graph equipped with vertex positions in `ℝⁿ`. -/
noncomputable def walkEuclidLen {V : Type*} {n : ℕ} {G : SimpleGraph V}
    (pos : V → EuclideanSpace ℝ (Fin n)) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ p => dist (pos u) (pos w) + walkEuclidLen pos p

@[simp]
theorem walkEuclidLen_nil {V : Type*} {n : ℕ} {G : SimpleGraph V}
    (pos : V → EuclideanSpace ℝ (Fin n)) (u : V) :
    walkEuclidLen pos (.nil : G.Walk u u) = 0 := rfl

@[simp]
theorem walkEuclidLen_cons {V : Type*} {n : ℕ} {G : SimpleGraph V}
    (pos : V → EuclideanSpace ℝ (Fin n)) {u w v : V} (h : G.Adj u w) (p : G.Walk w v) :
    walkEuclidLen pos (.cons h p) = dist (pos u) (pos w) + walkEuclidLen pos p := rfl

theorem walkEuclidLen_nonneg {V : Type*} {n : ℕ} {G : SimpleGraph V}
    (pos : V → EuclideanSpace ℝ (Fin n)) {u v : V} (p : G.Walk u v) :
    0 ≤ walkEuclidLen pos p := by
  induction p with
  | nil => simp
  | cons _ p ih => exact add_nonneg dist_nonneg ih

theorem walkEuclidLen_append {V : Type*} {n : ℕ} {G : SimpleGraph V}
    (pos : V → EuclideanSpace ℝ (Fin n)) {u w v : V} (p : G.Walk u w) (q : G.Walk w v) :
    walkEuclidLen pos (p.append q) = walkEuclidLen pos p + walkEuclidLen pos q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

theorem walkEuclidLen_reverse {V : Type*} {n : ℕ} {G : SimpleGraph V}
    (pos : V → EuclideanSpace ℝ (Fin n)) {u v : V} (p : G.Walk u v) :
    walkEuclidLen pos p.reverse = walkEuclidLen pos p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.reverse_cons, walkEuclidLen_append, ih, walkEuclidLen_cons, walkEuclidLen_nil,
      add_zero, walkEuclidLen_cons, add_comm]
    congr 1
    exact _root_.dist_comm _ _

namespace EuclideanRootedTree

/-- The unique simple path in `T` between two vertices `u` and `v`. -/
noncomputable def uniquePath {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) (u v : V) :
    T.graph.Path u v :=
  ⟨(T.isTree.existsUnique_path u v).choose, (T.isTree.existsUnique_path u v).choose_spec.1⟩

theorem uniquePath_eq_of_isPath {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) {u v : V}
    {p : T.graph.Walk u v} (hp : p.IsPath) : (T.uniquePath u v).1 = p :=
  (T.isTree.existsUnique_path u v).unique (T.uniquePath u v).2 hp

/-- The unique Euclidean tree distance between `u` and `v` along the tree path. -/
noncomputable def euclidTreeDist {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) (u v : V) :
    ℝ :=
  walkEuclidLen T.pos (T.uniquePath u v).1

theorem euclidTreeDist_def {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) (u v : V) :
    T.euclidTreeDist u v = walkEuclidLen T.pos (T.uniquePath u v).1 := rfl

@[simp]
theorem euclidTreeDist_self {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) (u : V) :
    T.euclidTreeDist u u = 0 := by
  rw [euclidTreeDist_def, T.uniquePath_eq_of_isPath Walk.IsPath.nil, walkEuclidLen_nil]

theorem euclidTreeDist_comm {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) (u v : V) :
    T.euclidTreeDist u v = T.euclidTreeDist v u := by
  rw [euclidTreeDist_def, euclidTreeDist_def,
    T.uniquePath_eq_of_isPath (T.uniquePath v u).2.reverse, walkEuclidLen_reverse]

theorem euclidTreeDist_nonneg {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) (u v : V) :
    0 ≤ T.euclidTreeDist u v :=
  walkEuclidLen_nonneg T.pos _

/-- The root path of a vertex `v` in `T`, connecting `T.root` to `v`. -/
noncomputable def rootPath {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) (v : V) :
    T.graph.Path T.root v :=
  T.uniquePath T.root v

/-- The Euclidean depth of vertex `v` in `T`: Euclidean length of its root path. -/
noncomputable def euclideanDepth {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) (v : V) : ℝ :=
  walkEuclidLen T.pos (T.rootPath v).1

theorem euclideanDepth_def {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) (v : V) :
    T.euclideanDepth v = T.euclidTreeDist T.root v := rfl

@[simp]
theorem euclideanDepth_root {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) :
    T.euclideanDepth T.root = 0 :=
  T.euclidTreeDist_self T.root

/-- A vertex `v` of `T` is a rooted leaf (childless vertex) if no vertex has `v` as an ancestor
except `v` itself. -/
def isRootedLeaf {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) (v : V) : Prop :=
  (v ≠ T.root ∧ isLeaf T.graph v) ∨ (v = T.root ∧ ∀ w : V, ¬ T.graph.Adj T.root w)

theorem isRootedLeaf_def {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) (v : V) :
    T.isRootedLeaf v =
      ((v ≠ T.root ∧ isLeaf T.graph v) ∨ (v = T.root ∧ ∀ w : V, ¬ T.graph.Adj T.root w)) :=
  rfl

@[simp, grind =]
theorem isRootedLeaf_iff {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) (v : V) :
    T.isRootedLeaf v ↔
      (v ≠ T.root ∧ isLeaf T.graph v) ∨ (v = T.root ∧ ∀ w : V, ¬ T.graph.Adj T.root w) :=
  Iff.rfl

/-- A Euclidean rooted tree is a LED (Leaves of Equal Depth) tree if all its degree-one leaves
have the same Euclidean depth. -/
def IsLEDTree {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) : Prop :=
  ∀ u v : V, isLeaf T.graph u → isLeaf T.graph v → T.euclideanDepth u = T.euclideanDepth v

theorem isLEDTree_def {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) :
    T.IsLEDTree =
      (∀ u v : V, isLeaf T.graph u → isLeaf T.graph v → T.euclideanDepth u = T.euclideanDepth v) :=
  rfl

@[simp, grind =]
theorem isLEDTree_iff {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) :
    T.IsLEDTree ↔
      ∀ u v : V, isLeaf T.graph u → isLeaf T.graph v → T.euclideanDepth u = T.euclideanDepth v :=
  Iff.rfl

/-- Rooted-leaf LED property (equivalent to `IsLEDTree` whenever the root is not degree `1`). -/
def IsRootedLEDTree {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) : Prop :=
  ∀ u v : V, T.isRootedLeaf u → T.isRootedLeaf v → T.euclideanDepth u = T.euclideanDepth v

theorem isRootedLEDTree_iff_isLEDTree_of_not_isLeaf_root {V : Type*} {n : ℕ}
    (T : EuclideanRootedTree V n) (hroot : ¬ isLeaf T.graph T.root) :
    T.IsRootedLEDTree ↔ T.IsLEDTree := by
  constructor
  · intro h u v hu hv
    have hu_ne : u ≠ T.root := fun heq ↦ hroot (heq ▸ hu)
    have hv_ne : v ≠ T.root := fun heq ↦ hroot (heq ▸ hv)
    exact h u v (Or.inl ⟨hu_ne, hu⟩) (Or.inl ⟨hv_ne, hv⟩)
  · intro h u v hu hv
    rcases hu with ⟨_, hu⟩ | ⟨rfl, hiso⟩ <;> rcases hv with ⟨_, hv⟩ | ⟨rfl, hiso2⟩
    · exact h u v hu hv
    · exfalso
      obtain ⟨w, hw⟩ := hu
      rcases T.isTree.connected T.root u with ⟨p⟩
      cases p with
      | nil => exact hiso2 w hw.1
      | cons hadj _ => exact hiso2 _ hadj
    · exfalso
      obtain ⟨w, hw⟩ := hv
      rcases T.isTree.connected T.root v with ⟨p⟩
      cases p with
      | nil => exact hiso w hw.1
      | cons hadj _ => exact hiso _ hadj
    · rfl

end EuclideanRootedTree

/-- Two Euclidean rooted trees have the same hanging type if there is a graph isomorphism matching
leaves and preserving leaf positions in `ℝⁿ`. -/
def IsHangingEquiv {V₁ V₂ : Type*} {n : ℕ}
    (T₁ : EuclideanRootedTree V₁ n) (T₂ : EuclideanRootedTree V₂ n) : Prop :=
  ∃ f : T₁.graph ≃g T₂.graph, ∀ v : V₁, isLeaf T₁.graph v → T₁.pos v = T₂.pos (f v)

theorem isHangingEquiv_def {V₁ V₂ : Type*} {n : ℕ}
    (T₁ : EuclideanRootedTree V₁ n) (T₂ : EuclideanRootedTree V₂ n) :
    IsHangingEquiv T₁ T₂ =
      (∃ f : T₁.graph ≃g T₂.graph, ∀ v : V₁, isLeaf T₁.graph v → T₁.pos v = T₂.pos (f v)) :=
  rfl

theorem isLeaf_map_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ ≃g G₂) (v : V₁) : isLeaf G₂ (f v) ↔ isLeaf G₁ v := by
  rw [isLeaf_iff, isLeaf_iff]
  constructor
  · rintro ⟨w, hw, huniq⟩
    refine ⟨f.symm w, by simpa using f.map_rel_iff.1 (by simpa using hw), fun u hu ↦ ?_⟩
    have hfu : f u = w := huniq (f u) (f.map_rel_iff.2 hu)
    simpa using congrArg f.symm hfu
  · rintro ⟨w, hw, huniq⟩
    refine ⟨f w, f.map_rel_iff.2 hw, fun u hu ↦ ?_⟩
    have hu' : G₁.Adj v (f.symm u) := by simpa using f.map_rel_iff.1 (by simpa using hu)
    have : f.symm u = w := huniq (f.symm u) hu'
    simpa using congrArg f this

theorem IsHangingEquiv.refl {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) :
    IsHangingEquiv T T :=
  ⟨Iso.refl, fun _ _ ↦ rfl⟩

theorem IsHangingEquiv.symm {V₁ V₂ : Type*} {n : ℕ}
    {T₁ : EuclideanRootedTree V₁ n} {T₂ : EuclideanRootedTree V₂ n}
    (h : IsHangingEquiv T₁ T₂) : IsHangingEquiv T₂ T₁ := by
  rcases h with ⟨f, hf⟩
  refine ⟨f.symm, fun w hw ↦ ?_⟩
  have hv : isLeaf T₁.graph (f.symm w) := by
    rw [← isLeaf_map_iff f]
    simpa using hw
  simpa using (hf (f.symm w) hv).symm

theorem IsHangingEquiv.trans {V₁ V₂ V₃ : Type*} {n : ℕ}
    {T₁ : EuclideanRootedTree V₁ n} {T₂ : EuclideanRootedTree V₂ n}
    {T₃ : EuclideanRootedTree V₃ n}
    (h₁₂ : IsHangingEquiv T₁ T₂) (h₂₃ : IsHangingEquiv T₂ T₃) : IsHangingEquiv T₁ T₃ := by
  rcases h₁₂ with ⟨f, hf⟩
  rcases h₂₃ with ⟨g, hg⟩
  refine ⟨f.trans g, fun v hv ↦ ?_⟩
  rw [hf v hv, hg (f v) ((isLeaf_map_iff f v).2 hv)]
  rfl

/-! #### Recursive LED Subtree Property & S-Tree Characterization -/

namespace EuclideanRootedTree

/-- Set of descendants of `v` in `T`, i.e. vertices whose root path passes through `v`. -/
def descendantSet {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) (v : V) : Set V :=
  {w : V | v ∈ (T.rootPath w).1.support}

theorem mem_descendantSet_self {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) (v : V) :
    v ∈ T.descendantSet v :=
  (T.rootPath v).1.end_mem_support

private lemma rootPath_takeUntil_append_dropUntil {V : Type*} {n : ℕ} [DecidableEq V]
    (T : EuclideanRootedTree V n) {v w : V} (hw : v ∈ (T.rootPath w).1.support) :
    ((T.rootPath w).1.takeUntil v hw).append ((T.rootPath w).1.dropUntil v hw) =
      (T.rootPath w).1 :=
  Walk.take_spec (T.rootPath w).1 hw

private lemma support_dropUntil_subset_descendantSet {V : Type*} {n : ℕ} [DecidableEq V]
    (T : EuclideanRootedTree V n) {v w : V} (hw : v ∈ (T.rootPath w).1.support) :
    ∀ x ∈ ((T.rootPath w).1.dropUntil v hw).support, x ∈ T.descendantSet v := by
  intro x hx
  let q := (T.rootPath w).1.dropUntil v hw
  change x ∈ q.support at hx
  have htake_path : (((T.rootPath w).1.takeUntil v hw).append (q.takeUntil x hx)).IsPath := by
    have hp := (T.rootPath w).2
    have happend : (((T.rootPath w).1.takeUntil v hw).append (q.takeUntil x hx)).append
        (q.dropUntil x hx) = (T.rootPath w).1 := by
      rw [← Walk.append_assoc, Walk.take_spec q hx, Walk.take_spec (T.rootPath w).1 hw]
    exact Walk.IsPath.of_append_left (p := ((T.rootPath w).1.takeUntil v hw).append
      (q.takeUntil x hx)) (q := q.dropUntil x hx) (happend.symm ▸ hp)
  have hrootx : (T.rootPath x).1 =
      ((T.rootPath w).1.takeUntil v hw).append (q.takeUntil x hx) :=
    T.uniquePath_eq_of_isPath htake_path
  change v ∈ (T.rootPath x).1.support
  rw [hrootx, Walk.mem_support_append_iff]
  exact Or.inl ((T.rootPath w).1.takeUntil v hw).end_mem_support

theorem induce_descendantSet_isTree {V : Type*} {n : ℕ}
    (T : EuclideanRootedTree V n) (v : V) : (T.graph.induce (T.descendantSet v)).IsTree := by
  classical
  have : Nonempty (T.descendantSet v) := ⟨⟨v, T.mem_descendantSet_self v⟩⟩
  refine ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩, T.isTree.isAcyclic.induce _⟩
  have h_reach_v : ∀ x (hx : x ∈ T.descendantSet v),
      (T.graph.induce (T.descendantSet v)).Reachable ⟨v, T.mem_descendantSet_self v⟩ ⟨x, hx⟩ := by
    intro x hx
    let q := (T.rootPath x).1.dropUntil v hx
    have hmem : ∀ z ∈ q.support, z ∈ T.descendantSet v :=
      T.support_dropUntil_subset_descendantSet hx
    exact ⟨q.induce (T.descendantSet v) hmem⟩
  exact (h_reach_v a ha).symm.trans (h_reach_v b hb)

/-- The descendant subtree of `T` rooted at `v`. -/
noncomputable def subtree {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n) (v : V) :
    EuclideanRootedTree (T.descendantSet v) n where
  graph := T.graph.induce (T.descendantSet v)
  isTree := T.induce_descendantSet_isTree v
  root := ⟨v, T.mem_descendantSet_self v⟩
  pos x := T.pos x.1

theorem euclideanDepth_eq_add_subtree {V : Type*} {n : ℕ}
    (T : EuclideanRootedTree V n) (v : V) (w : T.descendantSet v) :
    T.euclideanDepth w.1 = T.euclideanDepth v + (T.subtree v).euclideanDepth w := by
  classical
  have hv : v ∈ (T.rootPath w.1).1.support := w.2
  have htake : (T.rootPath v).1 = (T.rootPath w.1).1.takeUntil v hv :=
    T.uniquePath_eq_of_isPath ((T.rootPath w.1).2.takeUntil hv)
  let q := (T.rootPath w.1).1.dropUntil v hv
  have hq_mem : ∀ z ∈ q.support, z ∈ T.descendantSet v :=
    T.support_dropUntil_subset_descendantSet hv
  have hq_path : (q.induce (T.descendantSet v) hq_mem).IsPath := by
    rw [Walk.isPath_def, Walk.support_induce]
    have hnd : ((q.support.attachWith (· ∈ T.descendantSet v) hq_mem).map Subtype.val).Nodup := by
      simpa using ((T.rootPath w.1).2.dropUntil hv).support_nodup
    exact hnd.of_map
  have hsub : ((T.subtree v).rootPath w).1 = q.induce (T.descendantSet v) hq_mem :=
    (T.subtree v).uniquePath_eq_of_isPath hq_path
  have hlen_ind : ∀ {a b : V} (p : T.graph.Walk a b) (hp : ∀ z ∈ p.support, z ∈ T.descendantSet v),
      walkEuclidLen (T.subtree v).pos (p.induce (T.descendantSet v) hp) =
        walkEuclidLen T.pos p := by
    intro a b p hp
    induction p with
    | nil => rfl
    | cons h p ih =>
      simp only [Walk.induce_cons, walkEuclidLen_cons]
      rw [ih]
      rfl
  rw [euclideanDepth, euclideanDepth, euclideanDepth,
    ← T.rootPath_takeUntil_append_dropUntil hv, walkEuclidLen_append, htake]
  change walkEuclidLen T.pos ((T.rootPath w.1).1.takeUntil v hv) + walkEuclidLen T.pos q =
    walkEuclidLen T.pos ((T.rootPath w.1).1.takeUntil v hv) +
      walkEuclidLen (T.subtree v).pos ((T.subtree v).rootPath w).1
  rw [hsub]
  congr 1
  exact (hlen_ind q hq_mem).symm

private lemma mem_descendantSet_of_adj {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n)
    {v w z : V} (hw : w ∈ T.descendantSet v) (hz_ne : z ∉ (T.rootPath w).1.support)
    (hadj : T.graph.Adj w z) : z ∈ T.descendantSet v := by
  have hconc : ((T.rootPath w).1.concat hadj).IsPath :=
    (Walk.isPath_concat hadj).2 ⟨(T.rootPath w).2, hz_ne⟩
  have hrootz : (T.rootPath z).1 = (T.rootPath w).1.concat hadj :=
    T.uniquePath_eq_of_isPath hconc
  change v ∈ (T.rootPath z).1.support
  rw [hrootz, Walk.support_concat]
  exact List.mem_append_left _ hw

private lemma isLeaf_of_isLeaf_subtree {V : Type*} {n : ℕ} (T : EuclideanRootedTree V n)
    {v : V} {w : T.descendantSet v} (hw_ne : w.1 ≠ v)
    (hw_leaf : isLeaf (T.subtree v).graph w) : isLeaf T.graph w.1 := by
  classical
  rcases hw_leaf with ⟨u, hu, huniq⟩
  refine ⟨u.1, hu, fun z hz ↦ ?_⟩
  by_cases hz_desc : z ∈ T.descendantSet v
  · exact congrArg Subtype.val (huniq ⟨z, hz_desc⟩ hz)
  · exfalso
    have hw_not_mem : z ∉ (T.rootPath w.1).1.support := fun hmem ↦ by
      have hp_take : ((T.rootPath w.1).1.takeUntil z hmem).IsPath :=
        (T.rootPath w.1).2.takeUntil hmem
      have hrootz : (T.rootPath z).1 = (T.rootPath w.1).1.takeUntil z hmem :=
        T.uniquePath_eq_of_isPath hp_take
      have hv_take : v ∈ ((T.rootPath w.1).1.takeUntil z hmem).support := by
        by_cases hzv : v ∈ ((T.rootPath w.1).1.takeUntil z hmem).support
        · exact hzv
        · have hv_drop : v ∈ ((T.rootPath w.1).1.dropUntil z hmem).support := by
            have hw_mem : v ∈ (T.rootPath w.1).1.support := w.2
            rw [← Walk.take_spec (T.rootPath w.1).1 hmem, Walk.mem_support_append_iff] at hw_mem
            exact hw_mem.resolve_left hzv
          have h1 : (((T.rootPath w.1).1.takeUntil z hmem).concat hz.symm).IsPath := by
            rw [Walk.isPath_concat]
            refine ⟨hp_take, fun hw_in ↦ ?_⟩
            have hne_nil : ¬ ((T.rootPath w.1).1.dropUntil z hmem).Nil := by
              intro hnil
              have heq : z = w.1 := hnil.eq
              exact T.graph.ne_of_adj hz heq.symm
            have hlen_pos : 0 < ((T.rootPath w.1).1.dropUntil z hmem).length := by
              by_contra h0
              have hlen0 : ((T.rootPath w.1).1.dropUntil z hmem).length = 0 := by omega
              exact hne_nil ((Walk.length_eq_zero_iff).1 hlen0)
            have hsame : ((T.rootPath w.1).1.takeUntil z hmem).takeUntil w.1 hw_in =
                (T.rootPath w.1).1 := by
              have hs := (T.isTree.isAcyclic.subsingleton_path T.root w.1).elim
                ⟨((T.rootPath w.1).1.takeUntil z hmem).takeUntil w.1 hw_in,
                  hp_take.takeUntil hw_in⟩ (T.rootPath w.1)
              exact congrArg Subtype.val hs
            have hle := Walk.length_takeUntil_le_length
              ((T.rootPath w.1).1.takeUntil z hmem) hw_in
            rw [hsame] at hle
            have h3 := congrArg Walk.length (Walk.take_spec (T.rootPath w.1).1 hmem)
            rw [Walk.length_append] at h3
            omega
          have hlen1 : ((T.rootPath w.1).1.dropUntil z hmem).length = 1 := by
            have h2 := congrArg Walk.length (T.uniquePath_eq_of_isPath h1)
            have h3 := congrArg Walk.length (Walk.take_spec (T.rootPath w.1).1 hmem)
            rw [Walk.length_concat] at h2
            rw [Walk.length_append] at h3
            have hlen_sum : ((T.rootPath w.1).1.takeUntil z hmem).length +
                ((T.rootPath w.1).1.dropUntil z hmem).length = (T.rootPath w.1).1.length := h3
            have hlen_take : (T.rootPath w.1).1.length =
                ((T.rootPath w.1).1.takeUntil z hmem).length + 1 := h2
            omega
          cases hd : (T.rootPath w.1).1.dropUntil z hmem with
          | nil => simp [hd] at hlen1
          | cons hadj p =>
            have hlenp : p.length = 0 := by
              rw [hd, Walk.length_cons] at hlen1
              omega
            have hp_nil : p.Nil := (Walk.length_eq_zero_iff).1 hlenp
            cases hp_nil
            have hv_in : v ∈ ([z, w.1] : List V) := by
              simpa [hd, Walk.support_cons] using hv_drop
            simp only [List.mem_cons] at hv_in
            rcases hv_in with rfl | hvw
            · exact False.elim (hz_desc (T.mem_descendantSet_self v))
            · have heq : v = w.1 := by simpa using hvw
              exact False.elim (hw_ne heq.symm)
      exact hz_desc (by
        change v ∈ (T.rootPath z).1.support
        rw [hrootz]
        exact hv_take)
    exact hz_desc (T.mem_descendantSet_of_adj w.2 hw_not_mem hz)

/-- Every descendant subtree of a rooted LED tree is itself a rooted LED tree. -/
theorem IsRootedLEDTree.subtree {V : Type*} {n : ℕ} {T : EuclideanRootedTree V n}
    (hLED : T.IsRootedLEDTree) (v : V) : (T.subtree v).IsRootedLEDTree := by
  intro a b ha hb
  rcases ha with ⟨ha_ne, ha_leaf⟩ | ⟨rfl, ha_iso⟩ <;>
    rcases hb with ⟨hb_ne, hb_leaf⟩ | ⟨rfl, hb_iso⟩
  · have ha' : a.1 ≠ v := fun h ↦ ha_ne (Subtype.ext h)
    have hb' : b.1 ≠ v := fun h ↦ hb_ne (Subtype.ext h)
    have hrnil : (T.rootPath T.root).1 = Walk.nil :=
      T.uniquePath_eq_of_isPath Walk.IsPath.nil
    have haT : T.isRootedLeaf a.1 := Or.inl
      ⟨fun h ↦ ha' (by
        have hmem : v ∈ (T.rootPath a.1).1.support := a.2
        rw [h, hrnil, Walk.support_nil, List.mem_singleton] at hmem
        exact h.trans hmem.symm), isLeaf_of_isLeaf_subtree T ha' ha_leaf⟩
    have hbT : T.isRootedLeaf b.1 := Or.inl
      ⟨fun h ↦ hb' (by
        have hmem : v ∈ (T.rootPath b.1).1.support := b.2
        rw [h, hrnil, Walk.support_nil, List.mem_singleton] at hmem
        exact h.trans hmem.symm), isLeaf_of_isLeaf_subtree T hb' hb_leaf⟩
    have heq := hLED a.1 b.1 haT hbT
    rw [T.euclideanDepth_eq_add_subtree v a, T.euclideanDepth_eq_add_subtree v b] at heq
    linarith
  · exfalso
    have hb' : a.1 ≠ v := fun h ↦ ha_ne (Subtype.ext h)
    rcases (T.subtree v).isTree.connected (T.subtree v).root a with ⟨p⟩
    cases p with
    | nil => exact hb' rfl
    | cons hadj _ => exact hb_iso _ hadj
  · exfalso
    have hb' : b.1 ≠ v := fun h ↦ hb_ne (Subtype.ext h)
    rcases (T.subtree v).isTree.connected (T.subtree v).root b with ⟨p⟩
    cases p with
    | nil => exact hb' rfl
    | cons hadj _ => exact ha_iso _ hadj
  · rfl

/-- When the root of every descendant subtree is not of degree `1`, `IsLEDTree` passes to every
subtree. -/
theorem IsLEDTree.subtree {V : Type*} {n : ℕ} {T : EuclideanRootedTree V n}
    (hLED : T.IsLEDTree) (hroot : ¬ isLeaf T.graph T.root) (v : V)
    (hv_root : ¬ isLeaf (T.subtree v).graph (T.subtree v).root) :
    (T.subtree v).IsLEDTree :=
  ((T.subtree v).isRootedLEDTree_iff_isLEDTree_of_not_isLeaf_root hv_root).1
    (((T.isRootedLEDTree_iff_isLEDTree_of_not_isLeaf_root hroot).2 hLED).subtree v)

/-! #### S-Tree Characterization -/

section STree

variable {V : Type*} {n : ℕ}

/-- Euclidean eccentricity of a vertex `u` in a finite tree `T`. -/
noncomputable def eccentricity [Fintype V] [Nonempty V] (T : EuclideanRootedTree V n) (u : V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun v ↦ T.euclidTreeDist u v)

/-- A vertex `w` is eccentric to `u` in `T` if it maximizes `euclidTreeDist u ·`. -/
def isEccentricTo [Fintype V] [Nonempty V] (T : EuclideanRootedTree V n) (u w : V) : Prop :=
  T.euclidTreeDist u w = T.eccentricity u

/-- A vertex `u` is central in `T` if it minimizes `eccentricity`. -/
def isCentral [Fintype V] [Nonempty V] (T : EuclideanRootedTree V n) (u : V) : Prop :=
  ∀ v : V, T.eccentricity u ≤ T.eccentricity v

/-- A vertex `w` is peripheral in `T` if it maximizes `eccentricity`. -/
def isPeripheral [Fintype V] [Nonempty V] (T : EuclideanRootedTree V n) (w : V) : Prop :=
  ∀ v : V, T.eccentricity v ≤ T.eccentricity w

/-- A Euclidean tree `T` is a Euclidean S-tree if the set of peripheral vertices coincides with
the set of vertices eccentric to at least one central vertex. -/
def IsSTree [Fintype V] [Nonempty V] (T : EuclideanRootedTree V n) : Prop :=
  ∀ w : V, T.isPeripheral w ↔ ∃ c : V, T.isCentral c ∧ T.isEccentricTo c w

private lemma euclidTreeDist_triangle (T : EuclideanRootedTree V n) (u v w : V) :
    T.euclidTreeDist u w ≤ T.euclidTreeDist u v + T.euclidTreeDist v w := by
  classical
  let p := (T.uniquePath u v).1
  let q := (T.uniquePath v w).1
  have hsub : ∀ {a b : V} (r : T.graph.Walk a b),
      T.euclidTreeDist a b ≤ walkEuclidLen T.pos r := by
    intro a b r
    induction r using Walk.rec with
    | nil => simp
    | @cons x y z hxy r ih =>
      rw [walkEuclidLen_cons]
      by_cases hmem : x ∈ (T.uniquePath y z).1.support
      · have hsplit := Walk.take_spec (T.uniquePath y z).1 hmem
        have hlen := congrArg (walkEuclidLen T.pos) hsplit
        rw [walkEuclidLen_append] at hlen
        have hdrop : (T.uniquePath x z).1 = (T.uniquePath y z).1.dropUntil x hmem :=
          T.uniquePath_eq_of_isPath ((T.uniquePath y z).2.dropUntil hmem)
        have hxz : T.euclidTreeDist x z ≤ T.euclidTreeDist y z := by
          rw [euclidTreeDist_def, hdrop]
          have hnn := walkEuclidLen_nonneg T.pos ((T.uniquePath y z).1.takeUntil x hmem)
          rw [euclidTreeDist_def, ← hlen]
          linarith
        linarith [_root_.dist_nonneg (x := T.pos x) (y := T.pos y)]
      · have hp : (Walk.cons hxy (T.uniquePath y z).1).IsPath :=
          Walk.IsPath.cons (T.uniquePath y z).2 hmem
        have heq := T.uniquePath_eq_of_isPath hp
        rw [euclidTreeDist_def, heq, walkEuclidLen_cons]
        exact add_le_add_right ih (Dist.dist (T.pos x) (T.pos y))
  calc
    T.euclidTreeDist u w ≤ walkEuclidLen T.pos (p.append q) := hsub (p.append q)
    _ = T.euclidTreeDist u v + T.euclidTreeDist v w := walkEuclidLen_append T.pos p q

private lemma euclidTreeDist_eq_add_of_not_common_branch (T : EuclideanRootedTree V n)
    {u v : V} (hdisj : ∀ x ∈ (T.rootPath u).1.support, x ∈ (T.rootPath v).1.support → x = T.root) :
    T.euclidTreeDist u v = T.euclidTreeDist u T.root + T.euclidTreeDist T.root v := by
  classical
  have hp : ((T.rootPath u).1.reverse.append (T.rootPath v).1).IsPath := by
    rw [Walk.isPath_def]
    have hnd1 : ((T.rootPath u).1.reverse).support.Nodup := by
      simp [Walk.support_reverse, (T.rootPath u).2.support_nodup]
    have hnd2 : (T.rootPath v).1.support.Nodup := (T.rootPath v).2.support_nodup
    have h1 := Walk.support_append ((T.rootPath u).1.reverse) (T.rootPath v).1
    rw [h1]
    have htail : (((T.rootPath v).1.support).tail).Disjoint ((T.rootPath u).1.reverse).support := by
      rw [List.disjoint_left]
      intro x hx_tail hx_rev
      have hx_v : x ∈ (T.rootPath v).1.support := List.mem_of_mem_tail hx_tail
      have hx_u : x ∈ (T.rootPath u).1.support := by
        simpa [Walk.support_reverse] using hx_rev
      have hxr := hdisj x hx_u hx_v
      subst hxr
      cases hrv : (T.rootPath v).1 with
      | nil => rw [hrv] at hx_tail; simp at hx_tail
      | cons hadj q =>
        rw [hrv, Walk.support_cons, List.tail_cons] at hx_tail
        have hnd := (T.rootPath v).2.support_nodup
        rw [hrv, Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 hx_tail
    cases hrv : (T.rootPath v).1 with
    | nil =>
      simp
    | cons hadj q =>
      rw [Walk.support_cons, List.tail_cons]
      rw [hrv, Walk.support_cons, List.tail_cons] at htail
      rw [hrv, Walk.support_cons, List.nodup_cons] at hnd2
      exact hnd1.append hnd2.2 htail.symm
  have heq := T.uniquePath_eq_of_isPath hp
  rw [euclidTreeDist_def, heq, walkEuclidLen_append, walkEuclidLen_reverse]
  change walkEuclidLen T.pos (T.uniquePath T.root u).1 + T.euclidTreeDist T.root v =
    T.euclidTreeDist u T.root + T.euclidTreeDist T.root v
  rw [← euclidTreeDist_def, T.euclidTreeDist_comm T.root u]

private lemma exists_leaf_descendant_of_rootPath [Finite V] (T : EuclideanRootedTree V n)
    (v : V) (hv : v ≠ T.root) :
    ∃ l : V, isLeaf T.graph l ∧ v ∈ (T.rootPath l).1.support ∧
      T.euclideanDepth v ≤ T.euclideanDepth l := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hne : (Finset.univ.filter (fun w ↦ w ∈ T.descendantSet v)).Nonempty :=
    ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, T.mem_descendantSet_self v⟩⟩
  obtain ⟨l, hl_mem, hl_max⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun w ↦ w ∈ T.descendantSet v))
    (fun w ↦ (T.rootPath w).1.length) hne
  have hl_desc : l ∈ T.descendantSet v := (Finset.mem_filter.1 hl_mem).2
  have hl_ne_root : l ≠ T.root := by
    intro h
    have hv_mem : v ∈ (T.rootPath l).1.support := hl_desc
    rw [h] at hv_mem
    have hrnil : (T.rootPath T.root).1 = Walk.nil :=
      T.uniquePath_eq_of_isPath Walk.IsPath.nil
    rw [hrnil, Walk.support_nil, List.mem_singleton] at hv_mem
    exact hv hv_mem
  have hl_leaf : isLeaf T.graph l := by
    refine ⟨(T.rootPath l).1.penultimate,
      ((T.rootPath l).1.adj_penultimate (by
        intro hnil
        exact hl_ne_root hnil.eq.symm)).symm,
      fun z hz ↦ ?_⟩
    by_cases hz_supp : z ∈ (T.rootPath l).1.support
    · exact T.isTree.isAcyclic.eq_penultimate_of_adj_end (T.rootPath l).2 hz hz_supp
    · exfalso
      have hz_desc : z ∈ T.descendantSet v := T.mem_descendantSet_of_adj hl_desc hz_supp hz
      have hconc : ((T.rootPath l).1.concat hz).IsPath :=
        (Walk.isPath_concat hz).2 ⟨(T.rootPath l).2, hz_supp⟩
      have hrootz : (T.rootPath z).1 = (T.rootPath l).1.concat hz :=
        T.uniquePath_eq_of_isPath hconc
      have hle := hl_max z (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz_desc⟩)
      rw [hrootz, Walk.length_concat] at hle
      omega
  refine ⟨l, hl_leaf, hl_desc, ?_⟩
  have htake : (T.rootPath v).1 = (T.rootPath l).1.takeUntil v hl_desc :=
    T.uniquePath_eq_of_isPath ((T.rootPath l).2.takeUntil hl_desc)
  rw [euclideanDepth, euclideanDepth, ← T.rootPath_takeUntil_append_dropUntil hl_desc,
    walkEuclidLen_append, htake]
  linarith [walkEuclidLen_nonneg T.pos ((T.rootPath l).1.dropUntil v hl_desc)]

private lemma exists_leaf_on_other_branch [Fintype V] (T : EuclideanRootedTree V n)
    [DecidableRel T.graph.Adj] (hdeg : 2 ≤ T.graph.degree T.root) (u : V) :
    ∃ l : V, isLeaf T.graph l ∧
      (∀ x ∈ (T.rootPath u).1.support, x ∈ (T.rootPath l).1.support → x = T.root) := by
  classical
  by_cases hu : u = T.root
  · obtain ⟨y, hy⟩ := (Finset.card_pos.1 (by
      rw [T.graph.card_neighborFinset_eq_degree]; omega) :
      (T.graph.neighborFinset T.root).Nonempty)
    have hadj : T.graph.Adj T.root y := (mem_neighborFinset T.graph T.root y).1 hy
    obtain ⟨l, hl_leaf, _, _⟩ :=
      T.exists_leaf_descendant_of_rootPath y (T.graph.ne_of_adj hadj).symm
    refine ⟨l, hl_leaf, fun x hx _ ↦ ?_⟩
    subst hu
    have hrnil : (T.rootPath T.root).1 = Walk.nil :=
      T.uniquePath_eq_of_isPath Walk.IsPath.nil
    rw [hrnil, Walk.support_nil, List.mem_singleton] at hx
    exact hx
  · have hnot_nil : ¬ (T.rootPath u).1.Nil := fun hnil ↦ hu hnil.eq.symm
    have hpos : 0 < (T.rootPath u).1.length := by
      by_contra h0
      have hlen0 : (T.rootPath u).1.length = 0 := by omega
      exact hnot_nil ((Walk.length_eq_zero_iff).1 hlen0)
    let y₁ := (T.rootPath u).1.snd
    have hy₁_adj : T.graph.Adj T.root y₁ := (T.rootPath u).1.adj_snd hnot_nil
    have hy₁_mem : y₁ ∈ T.graph.neighborFinset T.root :=
      (mem_neighborFinset T.graph T.root y₁).2 hy₁_adj
    have hcard : 1 < (T.graph.neighborFinset T.root).card := by
      rw [T.graph.card_neighborFinset_eq_degree]; exact hdeg
    obtain ⟨y₂, hy₂_mem, hy₂_ne⟩ := Finset.exists_mem_ne hcard y₁
    have hy₂_adj : T.graph.Adj T.root y₂ := (mem_neighborFinset T.graph T.root y₂).1 hy₂_mem
    obtain ⟨l, hl_leaf, hl_desc, _⟩ :=
      T.exists_leaf_descendant_of_rootPath y₂ (T.graph.ne_of_adj hy₂_adj).symm
    refine ⟨l, hl_leaf, fun x hxu hxl ↦ ?_⟩
    by_contra hx_ne
    have htake_u : (T.rootPath x).1 = (T.rootPath u).1.takeUntil x hxu :=
      T.uniquePath_eq_of_isPath ((T.rootPath u).2.takeUntil hxu)
    have htake_l : (T.rootPath x).1 = (T.rootPath l).1.takeUntil x hxl :=
      T.uniquePath_eq_of_isPath ((T.rootPath l).2.takeUntil hxl)
    have hroot_y₂ : (T.rootPath y₂).1 = Walk.cons hy₂_adj Walk.nil := by
      have h2 : (Walk.cons hy₂_adj (Walk.nil : T.graph.Walk y₂ y₂)).IsPath := by
        simp [Walk.isPath_def, (T.graph.ne_of_adj hy₂_adj)]
      exact T.uniquePath_eq_of_isPath h2
    have htake_y₂ : (T.rootPath y₂).1 = (T.rootPath l).1.takeUntil y₂ hl_desc :=
      T.uniquePath_eq_of_isPath ((T.rootPath l).2.takeUntil hl_desc)
    have getVert_take_one : ∀ {a b : V} (p : T.graph.Walk a b) (hx : x ∈ p.support),
        0 < (p.takeUntil x hx).length → (p.takeUntil x hx).getVert 1 = p.getVert 1 := by
      intro a b p hx hlen
      have hsp := Walk.take_spec p hx
      have hgv := congrArg (fun w : T.graph.Walk a b ↦ w.getVert 1) hsp
      rw [Walk.getVert_append] at hgv
      split_ifs at hgv with hlt
      · exact hgv
      · have hle1 : (p.takeUntil x hx).length = 1 := by omega
        rw [← hgv, hle1]
        cases hp : p.takeUntil x hx with
        | nil => simp at hlen
        | cons _ q =>
          have hq0 : q.length = 0 := by rw [hp, Walk.length_cons] at hle1; omega
          have hq_nil : q.Nil := (Walk.length_eq_zero_iff).1 hq0
          cases hq_nil
          simp
    have hsnd1 : ∀ {a b : V} (p : T.graph.Walk a b), p.snd = p.getVert 1 := fun p ↦ by
      cases p <;> rfl
    have hsnd_u : (T.rootPath x).1.snd = y₁ := by
      have hnot_nil_x : ¬ (T.rootPath x).1.Nil := fun hnil ↦ hx_ne hnil.eq.symm
      have hlen_ux : 0 < ((T.rootPath u).1.takeUntil x hxu).length := by
        by_contra h0
        have hlen0 : ((T.rootPath u).1.takeUntil x hxu).length = 0 := by omega
        rw [← htake_u] at hlen0
        exact hnot_nil_x ((Walk.length_eq_zero_iff).1 hlen0)
      have hgv_u : (T.rootPath x).1.getVert 1 = (T.rootPath u).1.getVert 1 := by
        rw [htake_u]
        exact getVert_take_one (T.rootPath u).1 hxu hlen_ux
      simpa [y₁, hsnd1] using hgv_u
    have hsnd_l : (T.rootPath x).1.snd = y₂ := by
      have hnot_nil_x : ¬ (T.rootPath x).1.Nil := fun hnil ↦ hx_ne hnil.eq.symm
      have hlen_lx : 0 < ((T.rootPath l).1.takeUntil x hxl).length := by
        by_contra h0
        have hlen0 : ((T.rootPath l).1.takeUntil x hxl).length = 0 := by omega
        rw [← htake_l] at hlen0
        exact hnot_nil_x ((Walk.length_eq_zero_iff).1 hlen0)
      have hgv_l : (T.rootPath x).1.getVert 1 = (T.rootPath l).1.getVert 1 := by
        rw [htake_l]
        exact getVert_take_one (T.rootPath l).1 hxl hlen_lx
      have hgv_y₂ : (T.rootPath l).1.getVert 1 = y₂ := by
        have hsp := Walk.take_spec (T.rootPath l).1 hl_desc
        have hgv := congrArg (fun w : T.graph.Walk T.root l ↦ w.getVert 1) hsp
        rw [← htake_y₂, hroot_y₂, Walk.getVert_append] at hgv
        split_ifs at hgv
        · simp [Walk.length_cons] at *
        · simpa using hgv.symm
      rw [hsnd1, hgv_l, hgv_y₂]
    exact hy₂_ne (hsnd_l.symm.trans hsnd_u)

private lemma exists_leaf_with_rootPath_disjoint_of_ne [Fintype V] (T : EuclideanRootedTree V n)
    [DecidableRel T.graph.Adj] (hdeg : 2 ≤ T.graph.degree T.root) (u : V) :
    ∃ l : V, isLeaf T.graph l ∧
      T.euclidTreeDist u l = T.euclideanDepth u + T.euclideanDepth l := by
  obtain ⟨l, hl_leaf, hdisj⟩ := T.exists_leaf_on_other_branch hdeg u
  refine ⟨l, hl_leaf, ?_⟩
  rw [T.euclidTreeDist_eq_add_of_not_common_branch hdisj, euclideanDepth_def, euclideanDepth_def,
    T.euclidTreeDist_comm]

/-- Every finite nonempty Euclidean LED tree is a Euclidean S-tree: peripheral vertices coincide
with vertices eccentric to at least one central vertex. -/
theorem IsLEDTree.isSTree {V : Type*} [Fintype V] [Nonempty V]
    {n : ℕ} {T : EuclideanRootedTree V n} (hLED : T.IsLEDTree) : T.IsSTree := by
  classical
  by_cases hdeg : 2 ≤ T.graph.degree T.root
  · have hne_nb : (T.graph.neighborFinset T.root).Nonempty := Finset.card_pos.1 (by
      rw [T.graph.card_neighborFinset_eq_degree]; omega)
    obtain ⟨y, hy⟩ := hne_nb
    obtain ⟨l₀, hl₀_leaf, _⟩ := T.exists_leaf_descendant_of_rootPath y
      (T.graph.ne_of_adj ((mem_neighborFinset T.graph T.root y).1 hy)).symm
    let H : ℝ := T.euclideanDepth l₀
    have hH_nonneg : 0 ≤ H := by
      rw [show H = T.euclidTreeDist T.root l₀ from T.euclideanDepth_def l₀]
      exact T.euclidTreeDist_nonneg T.root l₀
    have hdepth_le_H : ∀ v : V, T.euclideanDepth v ≤ H := by
      intro v
      by_cases hv : v = T.root
      · rw [hv, euclideanDepth_root]; exact hH_nonneg
      · obtain ⟨l, hl_leaf, _, hle⟩ := T.exists_leaf_descendant_of_rootPath v hv
        simpa [H, hLED l l₀ hl_leaf hl₀_leaf] using hle
    have hecc_eq : ∀ u : V, T.eccentricity u = T.euclideanDepth u + H := by
      intro u
      apply le_antisymm
      · rw [eccentricity, Finset.sup'_le_iff]
        intro v _
        calc
          T.euclidTreeDist u v ≤ T.euclidTreeDist u T.root + T.euclidTreeDist T.root v :=
            T.euclidTreeDist_triangle u T.root v
          _ = T.euclideanDepth u + T.euclideanDepth v := by
            rw [T.euclidTreeDist_comm u T.root, euclideanDepth_def, euclideanDepth_def]
          _ ≤ T.euclideanDepth u + H := add_le_add_right (hdepth_le_H v) (T.euclideanDepth u)
      · obtain ⟨l, hl_leaf, hdist⟩ := T.exists_leaf_with_rootPath_disjoint_of_ne hdeg u
        have hl_H : T.euclideanDepth l = H := hLED l l₀ hl_leaf hl₀_leaf
        rw [← hl_H, ← hdist]
        exact Finset.le_sup' (fun v ↦ T.euclidTreeDist u v) (Finset.mem_univ l)
    have hecc_root : T.eccentricity T.root = H := by simp [hecc_eq]
    have hcentral_iff : ∀ c : V, T.isCentral c ↔ T.euclideanDepth c = 0 := by
      intro c
      constructor
      · intro hc
        have hle := hc T.root
        rw [hecc_eq, hecc_root] at hle
        linarith [T.euclidTreeDist_nonneg T.root c, euclideanDepth_def T c]
      · intro hc v
        rw [hecc_eq, hecc_eq, hc]
        linarith [T.euclidTreeDist_nonneg T.root v, euclideanDepth_def T v]
    have hperiph_iff : ∀ w : V, T.isPeripheral w ↔ T.euclideanDepth w = H := by
      intro w
      constructor
      · intro hw
        have hle := hw l₀
        rw [hecc_eq, hecc_eq] at hle
        have h1 : T.euclideanDepth l₀ = H := rfl
        linarith [hdepth_le_H w]
      · intro hw v
        rw [hecc_eq, hecc_eq, hw]
        linarith [hdepth_le_H v]
    intro w
    constructor
    · intro hw
      have hw_H : T.euclideanDepth w = H := (hperiph_iff w).1 hw
      refine ⟨T.root, (hcentral_iff T.root).2 (T.euclideanDepth_root), ?_⟩
      rw [isEccentricTo, hecc_root]
      exact hw_H
    · rintro ⟨c, hc, hcw⟩
      have hc0 : T.euclideanDepth c = 0 := (hcentral_iff c).1 hc
      rw [isEccentricTo, hecc_eq, hc0, zero_add] at hcw
      have hw_H : H ≤ T.euclideanDepth w := by
        have htri := T.euclidTreeDist_triangle c T.root w
        rw [T.euclidTreeDist_comm c T.root, ← euclideanDepth_def, hc0, zero_add,
          ← euclideanDepth_def] at htri
        linarith
      exact (hperiph_iff w).2 (le_antisymm (hdepth_le_H w) hw_H)
  · have hdepth0 : ∀ v : V, T.euclideanDepth v = 0 := by
      intro v
      by_cases hv : v = T.root
      · simp [hv]
      · obtain ⟨p⟩ := T.isTree.connected T.root v
        have hp_nnil : ¬ p.Nil := fun hn ↦ hv hn.eq.symm
        have hadj_r : T.graph.Adj T.root p.snd := p.adj_snd hp_nnil
        have hdeg1 : T.graph.degree T.root = 1 := by
          have hpos_deg : 0 < T.graph.degree T.root := by
            rw [← T.graph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.2 ⟨p.snd, (mem_neighborFinset T.graph T.root p.snd).2 hadj_r⟩
          omega
        have hroot_leaf : isLeaf T.graph T.root := (isLeaf_iff_degree_eq_one T.graph T.root).2 hdeg1
        obtain ⟨l, hl_leaf, _, hle⟩ := T.exists_leaf_descendant_of_rootPath v hv
        have hl0 : T.euclideanDepth l = 0 := by
          simpa using hLED l T.root hl_leaf hroot_leaf
        have hnn : 0 ≤ T.euclideanDepth v := by
          rw [euclideanDepth_def]; exact T.euclidTreeDist_nonneg T.root v
        linarith
    have hdist0 : ∀ u v : V, T.euclidTreeDist u v = 0 := by
      intro u v
      have htri := T.euclidTreeDist_triangle u T.root v
      rw [T.euclidTreeDist_comm u T.root, ← euclideanDepth_def, ← euclideanDepth_def,
        hdepth0 u, hdepth0 v, add_zero] at htri
      exact le_antisymm htri (T.euclidTreeDist_nonneg u v)
    have hecc0 : ∀ u : V, T.eccentricity u = 0 := by
      intro u
      apply le_antisymm
      · rw [eccentricity, Finset.sup'_le_iff]
        intro v _; simp [hdist0]
      · rw [eccentricity]
        have hle := Finset.le_sup' (fun v ↦ T.euclidTreeDist u v) (Finset.mem_univ u)
        rwa [hdist0 u u] at hle
    intro w
    refine ⟨fun _ ↦ ⟨T.root, fun v ↦ by simp [hecc0], by simp [isEccentricTo, hdist0, hecc0]⟩,
      fun _ v ↦ by simp [hecc0]⟩

private lemma pathGraph4_isTree :
    (SimpleGraph.fromRel fun a b : Fin 4 ↦ a.1 + 1 = b.1).IsTree := by
  classical
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b : Fin 4 ↦ a.1 + 1 = b.1
  have hadj01 : G.Adj 0 1 := ⟨by decide, Or.inl (by decide)⟩
  have hadj12 : G.Adj 1 2 := ⟨by decide, Or.inl (by decide)⟩
  have hadj23 : G.Adj 2 3 := ⟨by decide, Or.inl (by decide)⟩
  have hconn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ x : Fin 4, G.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact Reachable.refl 0
      · exact hadj01.reachable
      · exact hadj01.reachable.trans hadj12.reachable
      · exact (hadj01.reachable.trans hadj12.reachable).trans hadj23.reachable
    exact (h0 u).symm.trans (h0 v)
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hedge : G.edgeFinset = {s(0, 1), s(1, 2), s(2, 3)} := by
    ext e
    induction e using Sym2.ind with | _ u v
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    fin_cases u <;> fin_cases v <;> decide
  have hcard : Fintype.card G.edgeSet = 3 := by
    rw [← Set.toFinset_card G.edgeSet]
    have hts : G.edgeSet.toFinset = G.edgeFinset := rfl
    rw [hts, hedge]
    decide
  rw [hcard, Fintype.card_fin]

/-- Not every Euclidean S-tree is a LED tree: a 4-vertex path `0 - 1 - 2 - 3` in `ℝ¹` with unit
edge lengths and root `1` is a Euclidean S-tree (`central = {1, 2}`, `peripheral = {0, 3}`) whose
leaves `0` and `3` have distinct depths `1` and `2`. -/
theorem exists_sTree_not_isLEDTree :
    ∃ T : EuclideanRootedTree (Fin 4) 1, T.IsSTree ∧ ¬ T.IsLEDTree := by
  classical
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b : Fin 4 ↦ a.1 + 1 = b.1
  let pos : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun i ↦ WithLp.toLp 2 (fun _ ↦ (i : ℝ))
  let T : EuclideanRootedTree (Fin 4) 1 := ⟨G, pathGraph4_isTree, 1, pos⟩
  have h01 : G.Adj 0 1 := ⟨by decide, Or.inl (by decide)⟩
  have h12 : G.Adj 1 2 := ⟨by decide, Or.inl (by decide)⟩
  have h23 : G.Adj 2 3 := ⟨by decide, Or.inl (by decide)⟩
  have hdist_val : ∀ u v : Fin 4, dist (pos u) (pos v) = |(u : ℝ) - (v : ℝ)| := fun u v ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
    simp [pos, Real.dist_eq, Real.sqrt_sq_eq_abs]
  have hp01 : (Walk.cons h01 (Walk.nil : G.Walk 1 1)).IsPath := by simp [Walk.isPath_def]
  have hp12 : (Walk.cons h12 (Walk.nil : G.Walk 2 2)).IsPath := by simp [Walk.isPath_def]
  have hp23 : (Walk.cons h23 (Walk.nil : G.Walk 3 3)).IsPath := by simp [Walk.isPath_def]
  have hp02 : (Walk.cons h01 (Walk.cons h12 (Walk.nil : G.Walk 2 2))).IsPath := by
    simp [Walk.isPath_def]
  have hp13 : (Walk.cons h12 (Walk.cons h23 (Walk.nil : G.Walk 3 3))).IsPath := by
    simp [Walk.isPath_def]
  have hp03 : (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.nil : G.Walk 3 3)))).IsPath := by
    simp [Walk.isPath_def]
  have d01 : T.euclidTreeDist 0 1 = 1 := by
    rw [euclidTreeDist_def, T.uniquePath_eq_of_isPath hp01]
    simp only [walkEuclidLen_cons, walkEuclidLen_nil, add_zero]
    change dist (pos 0) (pos 1) = 1
    rw [hdist_val]; norm_num
  have d12 : T.euclidTreeDist 1 2 = 1 := by
    rw [euclidTreeDist_def, T.uniquePath_eq_of_isPath hp12]
    simp only [walkEuclidLen_cons, walkEuclidLen_nil, add_zero]
    change dist (pos 1) (pos 2) = 1
    rw [hdist_val]; norm_num
  have d23 : T.euclidTreeDist 2 3 = 1 := by
    rw [euclidTreeDist_def, T.uniquePath_eq_of_isPath hp23]
    simp only [walkEuclidLen_cons, walkEuclidLen_nil, add_zero]
    change dist (pos 2) (pos 3) = 1
    rw [hdist_val]; norm_num
  have d02 : T.euclidTreeDist 0 2 = 2 := by
    rw [euclidTreeDist_def, T.uniquePath_eq_of_isPath hp02]
    simp only [walkEuclidLen_cons, walkEuclidLen_nil, add_zero]
    change dist (pos 0) (pos 1) + dist (pos 1) (pos 2) = 2
    rw [hdist_val, hdist_val]; norm_num
  have d13 : T.euclidTreeDist 1 3 = 2 := by
    rw [euclidTreeDist_def, T.uniquePath_eq_of_isPath hp13]
    simp only [walkEuclidLen_cons, walkEuclidLen_nil, add_zero]
    change dist (pos 1) (pos 2) + dist (pos 2) (pos 3) = 2
    rw [hdist_val, hdist_val]; norm_num
  have d03 : T.euclidTreeDist 0 3 = 3 := by
    rw [euclidTreeDist_def, T.uniquePath_eq_of_isPath hp03]
    simp only [walkEuclidLen_cons, walkEuclidLen_nil, add_zero]
    change dist (pos 0) (pos 1) + (dist (pos 1) (pos 2) + dist (pos 2) (pos 3)) = 3
    rw [hdist_val, hdist_val, hdist_val]; norm_num
  have h_euclidDist : ∀ u v : Fin 4, T.euclidTreeDist u v = |(u : ℝ) - (v : ℝ)| := by
    intro u v
    fin_cases u <;> fin_cases v
    · simp
    · change T.euclidTreeDist 0 1 = _; rw [d01]; norm_num
    · change T.euclidTreeDist 0 2 = _; rw [d02]; norm_num
    · change T.euclidTreeDist 0 3 = _; rw [d03]; norm_num
    · change T.euclidTreeDist 1 0 = _; rw [euclidTreeDist_comm, d01]; norm_num
    · simp
    · change T.euclidTreeDist 1 2 = _; rw [d12]; norm_num
    · change T.euclidTreeDist 1 3 = _; rw [d13]; norm_num
    · change T.euclidTreeDist 2 0 = _; rw [euclidTreeDist_comm, d02]; norm_num
    · change T.euclidTreeDist 2 1 = _; rw [euclidTreeDist_comm, d12]; norm_num
    · simp
    · change T.euclidTreeDist 2 3 = _; rw [d23]; norm_num
    · change T.euclidTreeDist 3 0 = _; rw [euclidTreeDist_comm, d03]; norm_num
    · change T.euclidTreeDist 3 1 = _; rw [euclidTreeDist_comm, d13]; norm_num
    · change T.euclidTreeDist 3 2 = _; rw [euclidTreeDist_comm, d23]; norm_num
    · simp
  have hecc : ∀ u : Fin 4,
      T.eccentricity u = if u = 0 ∨ u = 3 then 3 else 2 := by
    intro u
    rw [eccentricity]
    have hmax : Finset.univ.sup' Finset.univ_nonempty (fun v : Fin 4 ↦ T.euclidTreeDist u v) =
        max (max (T.euclidTreeDist u 0) (T.euclidTreeDist u 1))
            (max (T.euclidTreeDist u 2) (T.euclidTreeDist u 3)) := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro v _; fin_cases v <;> simp [le_max_iff]
      · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
          exact Finset.le_sup' (fun v : Fin 4 ↦ T.euclidTreeDist u v) (Finset.mem_univ _)
    rw [hmax]
    fin_cases u <;> simp [h_euclidDist] <;> norm_num
  have hcentral : ∀ c : Fin 4, T.isCentral c ↔ c = 1 ∨ c = 2 := fun c ↦ by
    rw [isCentral]
    constructor
    · intro hc
      fin_cases c
      · have := hc 1; simp [hecc] at this; norm_num at this
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have := hc 1; simp [hecc] at this; norm_num at this
    · rintro (rfl | rfl) v <;> fin_cases v <;> simp [hecc] <;> norm_num
  have hperiph : ∀ w : Fin 4, T.isPeripheral w ↔ w = 0 ∨ w = 3 := fun w ↦ by
    rw [isPeripheral]
    constructor
    · intro hw
      fin_cases w
      · exact Or.inl rfl
      · have := hw 0; simp [hecc] at this; norm_num at this
      · have := hw 0; simp [hecc] at this; norm_num at this
      · exact Or.inr rfl
    · rintro (rfl | rfl) v <;> fin_cases v <;> simp [hecc] <;> norm_num
  refine ⟨T, fun w ↦ ?_, fun hLED ↦ ?_⟩
  · rw [hperiph w]
    constructor
    · rintro (rfl | rfl)
      · refine ⟨2, (hcentral 2).2 (Or.inr rfl), ?_⟩
        rw [isEccentricTo, hecc, h_euclidDist]; norm_num
      · refine ⟨1, (hcentral 1).2 (Or.inl rfl), ?_⟩
        rw [isEccentricTo, hecc, h_euclidDist]; norm_num
    · rintro ⟨c, hc, hcw⟩
      rw [hcentral] at hc
      rcases hc with rfl | rfl <;> fin_cases w <;>
        simp [isEccentricTo, hecc, h_euclidDist] at hcw ⊢ <;> norm_num at hcw
  · have h0leaf : isLeaf G 0 := ⟨1, h01, fun z hz ↦ by fin_cases z <;> simp_all [G]⟩
    have h3leaf : isLeaf G 3 := ⟨2, h23.symm, fun z hz ↦ by fin_cases z <;> simp_all [G]⟩
    have heq := hLED 0 3 h0leaf h3leaf
    rw [euclideanDepth_def, euclideanDepth_def, h_euclidDist, h_euclidDist] at heq
    norm_num [T] at heq

end STree

end EuclideanRootedTree

end GeneralTrees

end Papers.arxiv_2408_11385
