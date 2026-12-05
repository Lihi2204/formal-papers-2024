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

public import Papers.arxiv_2408_11385.Basic
public import Papers.arxiv_2408_11385.EuclideanTrees

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Euclidean Tree Bridge and Left/Right Leaf-Path Incidence Structure

Realization of full binary tree configurations as general `EuclideanRootedTree` instances
(`toEuclideanTree`), equivalence of the left/right leaf-path feasible set with equal leaf
depths and `IsLEDTree`, hanging-type equivalence across inner placements, and the combinatorial
incidence structure of left/right leaf paths governing convex-relaxation KKT multipliers
`phiCoef` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2408.11385».toEuclideanTree`: realization of `(t, leaves, β)` as a
  `EuclideanRootedTree (TreeVertex t) n`, with `@[simp]` field lemmas.
- `Papers.«arxiv-2408.11385».mem_feasibleSet_iff_leafDepths`,
  `Papers.«arxiv-2408.11385».isLeaf_toSimpleGraph_iff`,
  `Papers.«arxiv-2408.11385».euclideanDepth_toEuclideanTree`,
  `Papers.«arxiv-2408.11385».mem_feasibleSet_iff_isLEDTree`,
  `Papers.«arxiv-2408.11385».toEuclideanTree_isHangingEquiv`: equivalence of the leaf-path
  feasible set, equal leaf root-path lengths, and `IsLEDTree`, plus hanging-type invariance.
- `Papers.«arxiv-2408.11385».disjoint_leftLeafPath_rightLeafPath`,
  `Papers.«arxiv-2408.11385».mem_leftLeafPathEdges_edge_iff`: disjointness and edge-membership
  characterization for leftmost leaf paths.
- `Papers.«arxiv-2408.11385».phiCoef`, `Papers.«arxiv-2408.11385».sum_phiCoef_mul`,
  `Papers.«arxiv-2408.11385».phiCoef_self_true`, `Papers.«arxiv-2408.11385».phiCoef_ne_true`,
  `Papers.«arxiv-2408.11385».phiCoef_root_false`,
  `Papers.«arxiv-2408.11385».phiCoef_ne_root_false`,
  `Papers.«arxiv-2408.11385».phiCoef_child_false`: constraint incidence coefficients and
  equations for convex-relaxation KKT dual multipliers.

## Source correspondence

Anchored to `Length-minimizing_LED_Trees_0824.tex`
(`arXiv:2408.11385v1`, `\label{secIntroduction}`, `\label{secLengthMinimizingLEDTrees}`,
`\label{secConvexRelaxation}`):

- `\label{secIntroduction}`, `\label{DefLEDTree}`, `\label{defHangingType}`: `toEuclideanTree`,
  `isLeaf_toSimpleGraph_iff`, `euclideanDepth_toEuclideanTree`,
  `mem_feasibleSet_iff_isLEDTree`, `toEuclideanTree_isHangingEquiv`.
- `\label{secLengthMinimizingLEDTrees}`, `\label{eqConstraintsLeaves}`,
  `\label{eqOriginalMinProblem}`: `mem_feasibleSet_iff_leafDepths`,
  `disjoint_leftLeafPath_rightLeafPath`, `mem_leftLeafPathEdges_edge_iff`.
- `\label{secConvexRelaxation}`, `\label{eqPhi}` (and incidence identities for
  `\label{eqYi_R}`, `\label{eqYr_L}`, `\label{eqYi_L}`): `phiCoef`, `sum_phiCoef_mul`,
  `phiCoef_self_true`, `phiCoef_ne_true`, `phiCoef_true_eq`, `phiCoef_root_false`,
  `phiCoef_ne_root_false`, `phiCoef_root_false_add_true`, `phiCoef_child_false`,
  `phiCoef_child_false_add_true`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_11385

open SimpleGraph Finset

/-! ### 1. Euclidean Tree Bridge and Leaf-Depth Equivalence -/

section EuclideanBridge

variable {t : BinaryTree Unit} {n : ℕ}

/-- The Euclidean rooted tree `Ψ_β` associated to `(t, leaves, β)`. -/
def toEuclideanTree (t : BinaryTree Unit)
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    EuclideanRootedTree (TreeVertex t) n where
  graph := toSimpleGraph t
  isTree := toSimpleGraph_isTree t
  root := rootVertex t
  pos := fullPos leaves β

/-- The underlying graph of `toEuclideanTree t leaves β` is `toSimpleGraph t`. -/
@[simp] theorem toEuclideanTree_graph (t : BinaryTree Unit)
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    (toEuclideanTree t leaves β).graph = toSimpleGraph t := rfl

/-- The root of `toEuclideanTree t leaves β` is `rootVertex t`. -/
@[simp] theorem toEuclideanTree_root (t : BinaryTree Unit)
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    (toEuclideanTree t leaves β).root = rootVertex t := rfl

/-- The vertex placement of `toEuclideanTree t leaves β` is `fullPos leaves β`. -/
@[simp] theorem toEuclideanTree_pos (t : BinaryTree Unit)
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    (toEuclideanTree t leaves β).pos = fullPos leaves β := rfl

private def leftmostLeaf : ∀ t : BinaryTree Unit, LeafVertex t
  | .nil => .here
  | .node () l _ => .left (leftmostLeaf l)

private lemma rootPathEdges_leftmostLeaf (t : BinaryTree Unit) :
    rootPathEdges (Sum.inr (leftmostLeaf t)) = leftLeafPathEdges (rootVertex t) := by
  induction t with
  | nil =>
    rw [leftmostLeaf, rootPathEdges_nil_inr, rootVertex_nil, leftLeafPathEdges_inr]
  | node u l r ihl _ =>
    cases u
    rw [leftmostLeaf, rootPathEdges_node_left_inr, rootVertex_node,
      leftLeafPathEdges_node_root, ihl]

private lemma leafRootPath_sum_eq_add_subtreeHeight :
    ∀ (t : BinaryTree Unit) (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
      (β : InnerVertex t → EuclideanSpace ℝ (Fin n)),
      β ∈ feasibleSet leaves →
      ∀ l : LeafVertex t,
        ∑ e ∈ rootPathEdges (Sum.inr l), edgeLen leaves β e =
          subtreeHeight leaves β (rootVertex t) := by
  intro t
  induction t with
  | nil =>
    intro leaves β _ l
    cases l
    simp [subtreeHeight_def, vertexHeight_def]
  | node u ltree rtree ihl ihr =>
    cases u
    intro leaves β hβ l
    let leavesL : LeafVertex ltree → EuclideanSpace ℝ (Fin n) := fun x ↦ leaves (.left x)
    let leavesR : LeafVertex rtree → EuclideanSpace ℝ (Fin n) := fun x ↦ leaves (.right x)
    let βL : InnerVertex ltree → EuclideanSpace ℝ (Fin n) := fun x ↦ β (.left x)
    let βR : InnerVertex rtree → EuclideanSpace ℝ (Fin n) := fun x ↦ β (.right x)
    obtain ⟨hroot_eq, hβL, hβR⟩ := (mem_feasibleSet_node_iff leaves β).1 hβ
    have hsubL : subtreeHeight leavesL βL (rootVertex ltree) =
        subtreeHeight leaves β (leftChild (t := .node () ltree rtree) .root) := by
      rw [leftChild_root, subtreeHeight_left_map]
    have hsubR : subtreeHeight leavesR βR (rootVertex rtree) =
        subtreeHeight leaves β (rightChild (t := .node () ltree rtree) .root) := by
      rw [rightChild_root, subtreeHeight_right_map]
    have hroot_sum : subtreeHeight leaves β (rootVertex (.node () ltree rtree)) =
        edgeLen leaves β (.root, false) + subtreeHeight leavesL βL (rootVertex ltree) := by
      rw [rootVertex_node, subtreeHeight_inl, hsubL]
    cases l with
    | left lv =>
      rw [rootPathEdges_node_left_inr, Finset.sum_insert (by simp),
        Finset.sum_image (by intro x _ y _ h; exact left_prod_inj h)]
      have hih := ihl leavesL βL hβL lv
      calc
        edgeLen leaves β (.root, false) +
            ∑ x ∈ rootPathEdges (Sum.inr lv), edgeLen leaves β (.left x.1, x.2)
          = edgeLen leaves β (.root, false) +
              ∑ x ∈ rootPathEdges (Sum.inr lv), edgeLen leavesL βL x := by
            congr 1
            exact Finset.sum_congr rfl fun x _ ↦ (edgeLen_left_map leaves β x).symm
        _ = edgeLen leaves β (.root, false) + subtreeHeight leavesL βL (rootVertex ltree) := by
            rw [hih]
        _ = subtreeHeight leaves β (rootVertex (.node () ltree rtree)) := hroot_sum.symm
    | right rv =>
      rw [rootPathEdges_node_right_inr, Finset.sum_insert (by simp),
        Finset.sum_image (by intro x _ y _ h; exact right_prod_inj h)]
      have hih := ihr leavesR βR hβR rv
      calc
        edgeLen leaves β (.root, true) +
            ∑ x ∈ rootPathEdges (Sum.inr rv), edgeLen leaves β (.right x.1, x.2)
          = edgeLen leaves β (.root, true) +
              ∑ x ∈ rootPathEdges (Sum.inr rv), edgeLen leavesR βR x := by
            congr 1
            exact Finset.sum_congr rfl fun x _ ↦ (edgeLen_right_map leaves β x).symm
        _ = edgeLen leaves β (.root, true) + subtreeHeight leavesR βR (rootVertex rtree) := by
            rw [hih]
        _ = edgeLen leaves β (.root, true) +
              subtreeHeight leaves β (rightChild (t := .node () ltree rtree) .root) := by
            rw [hsubR]
        _ = edgeLen leaves β (.root, false) +
              subtreeHeight leaves β (leftChild (t := .node () ltree rtree) .root) := hroot_eq.symm
        _ = subtreeHeight leaves β (rootVertex (.node () ltree rtree)) := by
            rw [← hsubL, ← hroot_sum]

/-- Equivalence between `β ∈ feasibleSet leaves` and equal root-path sums over all leaves
`l₁ l₂ : LeafVertex t`. -/
theorem mem_feasibleSet_iff_leafDepths (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    β ∈ feasibleSet leaves ↔
      ∀ l₁ l₂ : LeafVertex t,
        (∑ e ∈ rootPathEdges (Sum.inr l₁), edgeLen leaves β e) =
          ∑ e ∈ rootPathEdges (Sum.inr l₂), edgeLen leaves β e := by
  constructor
  · intro hβ l₁ l₂
    rw [leafRootPath_sum_eq_add_subtreeHeight t leaves β hβ l₁,
      leafRootPath_sum_eq_add_subtreeHeight t leaves β hβ l₂]
  · induction t with
    | nil =>
      intro _
      rw [mem_feasibleSet_iff]
      intro i
      exact nomatch i
    | node u ltree rtree ihl ihr =>
      cases u
      intro h
      let leavesL : LeafVertex ltree → EuclideanSpace ℝ (Fin n) := fun x ↦ leaves (.left x)
      let leavesR : LeafVertex rtree → EuclideanSpace ℝ (Fin n) := fun x ↦ leaves (.right x)
      let βL : InnerVertex ltree → EuclideanSpace ℝ (Fin n) := fun x ↦ β (.left x)
      let βR : InnerVertex rtree → EuclideanSpace ℝ (Fin n) := fun x ↦ β (.right x)
      have hβL : βL ∈ feasibleSet leavesL := by
        apply ihl leavesL βL
        intro l₁ l₂
        have heq := h (.left l₁) (.left l₂)
        rw [rootPathEdges_node_left_inr, rootPathEdges_node_left_inr,
          Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_image (by intro x _ y _ hxy; exact left_prod_inj hxy),
          Finset.sum_image (by intro x _ y _ hxy; exact left_prod_inj hxy)] at heq
        have h1 : ∑ x ∈ rootPathEdges (Sum.inr l₁), edgeLen leaves β (.left x.1, x.2) =
            ∑ x ∈ rootPathEdges (Sum.inr l₁), edgeLen leavesL βL x :=
          Finset.sum_congr rfl fun x _ ↦ (edgeLen_left_map leaves β x).symm
        have h2 : ∑ x ∈ rootPathEdges (Sum.inr l₂), edgeLen leaves β (.left x.1, x.2) =
            ∑ x ∈ rootPathEdges (Sum.inr l₂), edgeLen leavesL βL x :=
          Finset.sum_congr rfl fun x _ ↦ (edgeLen_left_map leaves β x).symm
        linarith
      have hβR : βR ∈ feasibleSet leavesR := by
        apply ihr leavesR βR
        intro r₁ r₂
        have heq := h (.right r₁) (.right r₂)
        rw [rootPathEdges_node_right_inr, rootPathEdges_node_right_inr,
          Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_image (by intro x _ y _ hxy; exact right_prod_inj hxy),
          Finset.sum_image (by intro x _ y _ hxy; exact right_prod_inj hxy)] at heq
        have h1 : ∑ x ∈ rootPathEdges (Sum.inr r₁), edgeLen leaves β (.right x.1, x.2) =
            ∑ x ∈ rootPathEdges (Sum.inr r₁), edgeLen leavesR βR x :=
          Finset.sum_congr rfl fun x _ ↦ (edgeLen_right_map leaves β x).symm
        have h2 : ∑ x ∈ rootPathEdges (Sum.inr r₂), edgeLen leaves β (.right x.1, x.2) =
            ∑ x ∈ rootPathEdges (Sum.inr r₂), edgeLen leavesR βR x :=
          Finset.sum_congr rfl fun x _ ↦ (edgeLen_right_map leaves β x).symm
        linarith
      have hroot :
          edgeLen leaves β (.root, false) +
            subtreeHeight leaves β (leftChild (t := .node () ltree rtree) .root) =
          edgeLen leaves β (.root, true) +
            subtreeHeight leaves β (rightChild (t := .node () ltree rtree) .root) := by
        have heq := h (.left (leftmostLeaf ltree)) (.right (leftmostLeaf rtree))
        have hl : rootPathEdges (Sum.inr (.left (leftmostLeaf ltree))) =
            leftLeafPath (t := .node () ltree rtree) .root := by
          rw [leftLeafPath_def, leftLeafPathEdges_rootVertex_left, ← rootPathEdges_leftmostLeaf,
            rootPathEdges_node_left_inr]
        have hr : rootPathEdges (Sum.inr (.right (leftmostLeaf rtree))) =
            rightLeafPath (t := .node () ltree rtree) .root := by
          rw [rightLeafPath_def, leftLeafPathEdges_rootVertex_right, ← rootPathEdges_leftmostLeaf,
            rootPathEdges_node_right_inr]
        rw [hl, hr, leftLeafPath_def, rightLeafPath_def,
          Finset.sum_insert (by rw [← child_false]; exact not_mem_leftLeafPathEdges_self _ false),
          Finset.sum_insert (by rw [← child_true]; exact not_mem_leftLeafPathEdges_self _ true)]
          at heq
        simpa only [subtreeHeight_def, vertexHeight_def] using heq
      exact (mem_feasibleSet_node_iff leaves β).2 ⟨hroot, hβL, hβR⟩

private lemma toSimpleGraph_edgeFinset_eq (t : BinaryTree Unit)
    [DecidableRel (toSimpleGraph t).Adj] :
    (toSimpleGraph t).edgeFinset =
      Finset.univ.image (fun e : TreeEdge t ↦ s(Sum.inl e.1, child e.1 e.2)) := by
  let S : Finset (Sym2 (TreeVertex t)) :=
    Finset.univ.image (fun e : TreeEdge t ↦ s(Sum.inl e.1, child e.1 e.2))
  have hsub : S ⊆ (toSimpleGraph t).edgeFinset := by
    intro e he
    rcases Finset.mem_image.1 he with ⟨⟨i, b⟩, _, rfl⟩
    rw [mem_edgeFinset, mem_edgeSet]
    exact toSimpleGraph_adj_child i b
  have hinj : Function.Injective (fun e : TreeEdge t ↦ s(Sum.inl e.1, child e.1 e.2)) := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi : i₁ = i₂ := Sum.inl.inj h1
      subst hi; obtain ⟨_, hb⟩ := child_eq_iff.1 h2; subst hb; rfl
    · exfalso
      have hl1 := innerDepth_lt_of_child_eq_inl i₂ b₂ i₁ h1.symm
      have hl2 := innerDepth_lt_of_child_eq_inl i₁ b₁ i₂ h2
      omega
  have hcard_S : S.card = Fintype.card (TreeEdge t) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have htree := (isTree_iff_connected_and_card.1 (toSimpleGraph_isTree t)).2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card] at htree
  have hts : (toSimpleGraph t).edgeSet.toFinset = (toSimpleGraph t).edgeFinset := rfl
  rw [hts] at htree
  have hcard_eq : (toSimpleGraph t).edgeFinset.card = S.card := by
    rw [hcard_S, Fintype.card_prod, Fintype.card_bool, card_innerVertex]
    have hV : Fintype.card (TreeVertex t) = 2 * t.numNodes + 1 := by
      rw [Fintype.card_sum, card_innerVertex, card_leafVertex]; omega
    omega
  exact (Finset.eq_of_subset_of_card_le hsub hcard_eq.le).symm

private lemma toSimpleGraph_adj_iff {t : BinaryTree Unit} {u v : TreeVertex t} :
    (toSimpleGraph t).Adj u v ↔
      (∃ i b, u = Sum.inl i ∧ v = child i b) ∨ (∃ i b, v = Sum.inl i ∧ u = child i b) := by
  classical
  constructor
  · intro huv
    have he : s(u, v) ∈ (toSimpleGraph t).edgeFinset := by
      rw [mem_edgeFinset, mem_edgeSet]
      exact huv
    rw [toSimpleGraph_edgeFinset_eq t, Finset.mem_image] at he
    rcases he with ⟨⟨i, b⟩, _, h⟩
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨i, b, h1.symm, h2.symm⟩
    · exact Or.inr ⟨i, b, h1.symm, h2.symm⟩
  · rintro (⟨i, b, rfl, rfl⟩ | ⟨i, b, rfl, rfl⟩)
    · exact toSimpleGraph_adj_child i b
    · exact (toSimpleGraph t).adj_symm (toSimpleGraph_adj_child i b)

private lemma isLeaf_toSimpleGraph_of_inr {t : BinaryTree Unit} (l : LeafVertex t)
    (ht : t ≠ .nil) : isLeaf (toSimpleGraph t) (Sum.inr l) := by
  obtain ⟨p, b, hp⟩ : ∃ p b, child p b = Sum.inr l := by
    induction t with
    | nil => exact absurd rfl ht
    | node u l0 r0 ihl ihr =>
      cases u
      cases l with
      | left ll =>
        cases l0 with
        | nil =>
          cases ll
          exact ⟨.root, false, by rw [child_false, leftChild_root, rootVertex_nil]; rfl⟩
        | node ul ll0 rl0 =>
          obtain ⟨p, b, hp⟩ := ihl ll (by simp)
          exact ⟨.left p, b, by rw [child_left, hp]; rfl⟩
      | right lr =>
        cases r0 with
        | nil =>
          cases lr
          exact ⟨.root, true, by rw [child_true, rightChild_root, rootVertex_nil]; rfl⟩
        | node ur lr0 rr0 =>
          obtain ⟨p, b, hp⟩ := ihr lr (by simp)
          exact ⟨.right p, b, by rw [child_right, hp]; rfl⟩
  rw [isLeaf_iff]
  refine ⟨Sum.inl p, ?_, fun z hz ↦ ?_⟩
  · simpa [hp] using (toSimpleGraph t).adj_symm (toSimpleGraph_adj_child p b)
  · rcases toSimpleGraph_adj_iff.1 hz with ⟨i, b0, h1, _⟩ | ⟨i, b0, rfl, h2⟩
    · exact absurd h1 (by simp)
    · obtain ⟨rfl, rfl⟩ := child_eq_iff.1 (hp.trans h2)
      rfl

private lemma not_isLeaf_toSimpleGraph_of_inl {t : BinaryTree Unit} (i : InnerVertex t) :
    ¬ isLeaf (toSimpleGraph t) (Sum.inl i) := by
  rw [isLeaf_iff]
  rintro ⟨_, _, huniq⟩
  have hL := toSimpleGraph_adj_child i false
  have hR := toSimpleGraph_adj_child i true
  exact absurd (child_eq_iff.1 ((huniq _ hL).trans (huniq _ hR).symm)).2 (by decide)

/-- A vertex of `toSimpleGraph t` is a degree-one leaf iff it is a leaf vertex of a non-trivial
tree `t ≠ .nil`. -/
theorem isLeaf_toSimpleGraph_iff {t : BinaryTree Unit} (v : TreeVertex t) :
    isLeaf (toSimpleGraph t) v ↔ ∃ l : LeafVertex t, v = Sum.inr l ∧ t ≠ .nil := by
  constructor
  · intro hv
    cases v with
    | inl i => exact absurd hv (not_isLeaf_toSimpleGraph_of_inl i)
    | inr l =>
      refine ⟨l, rfl, fun ht ↦ ?_⟩
      subst ht
      rw [isLeaf_iff] at hv
      rcases hv with ⟨w, hw, _⟩
      rcases toSimpleGraph_adj_iff.1 hw with ⟨i, _, _⟩ | ⟨i, _, _⟩ <;> exact nomatch i
  · rintro ⟨l, rfl, ht⟩
    exact isLeaf_toSimpleGraph_of_inr l ht

private lemma walkEuclidLen_map {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (pos₂ : V₂ → EuclideanSpace ℝ (Fin n)) (pos₁ : V₁ → EuclideanSpace ℝ (Fin n))
    (f : G₁ →g G₂) (hpos : ∀ x, pos₂ (f x) = pos₁ x) {a b : V₁} (w : G₁.Walk a b) :
    walkEuclidLen pos₂ (w.map f) = walkEuclidLen pos₁ w := by
  induction w with
  | nil => rfl
  | cons _ q ihq =>
    simp only [Walk.map_cons, walkEuclidLen_cons]
    rw [hpos, hpos, ihq]

private lemma mem_rootPathEdges_to_walkToRoot :
    ∀ {t : BinaryTree Unit} (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
      (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (v : TreeVertex t),
      walkEuclidLen (fullPos leaves β) (walkToRoot t v) =
        ∑ e ∈ rootPathEdges v, edgeLen leaves β e := by
  intro t'
  induction t' with
  | nil =>
    intro leaves' β' v
    cases v with
    | inl i => exact nomatch i
    | inr l =>
      cases l
      simp only [rootPathEdges_nil_inr, Finset.sum_empty]
      exact walkEuclidLen_nil _ _
  | node u l r ihl ihr =>
    cases u
    intro leaves' β' v
    let leavesL : LeafVertex l → EuclideanSpace ℝ (Fin n) := fun x ↦ leaves' (.left x)
    let leavesR : LeafVertex r → EuclideanSpace ℝ (Fin n) := fun x ↦ leaves' (.right x)
    let βL : InnerVertex l → EuclideanSpace ℝ (Fin n) := fun x ↦ β' (.left x)
    let βR : InnerVertex r → EuclideanSpace ℝ (Fin n) := fun x ↦ β' (.right x)
    have hstepL : dist (fullPos leaves' β' (rootVertex (.node () l r)))
        (fullPos leaves' β' ((rootVertex l).map InnerVertex.left LeafVertex.left)) =
        edgeLen leaves' β' (.root, false) := by
      rw [edgeLen_left, ← leftChild_root, rootVertex_node, fullPos_inl]
    have hstepR : dist (fullPos leaves' β' (rootVertex (.node () l r)))
        (fullPos leaves' β' ((rootVertex r).map InnerVertex.right LeafVertex.right)) =
        edgeLen leaves' β' (.root, true) := by
      rw [edgeLen_right, ← rightChild_root, rootVertex_node, fullPos_inl]
    cases v with
    | inl iv =>
      cases iv with
      | root =>
        simp only [rootPathEdges_node_root, Finset.sum_empty]
        exact walkEuclidLen_nil _ _
      | left il =>
        have hih := ihl leavesL βL (.inl il)
        have hm := walkEuclidLen_map (fullPos leaves' β') (fullPos leavesL βL)
          ⟨Sum.map InnerVertex.left LeafVertex.left, toSimpleGraph_adj_left_map⟩
          (fun x ↦ (fullPos_left_map leaves' β' x).symm) (walkToRoot l (.inl il))
        change dist (fullPos leaves' β' (rootVertex (.node () l r)))
            (fullPos leaves' β' ((rootVertex l).map InnerVertex.left LeafVertex.left)) +
            walkEuclidLen (fullPos leaves' β') _ = _
        rw [hstepL, rootPathEdges_node_left_inl, Finset.sum_insert (by simp),
          Finset.sum_image (by intro x _ y _ h; exact left_prod_inj h)]
        congr 1
        exact hm.trans (hih.trans (Finset.sum_congr rfl fun e _ ↦ edgeLen_left_map leaves' β' e))
      | right ir =>
        have hih := ihr leavesR βR (.inl ir)
        have hm := walkEuclidLen_map (fullPos leaves' β') (fullPos leavesR βR)
          ⟨Sum.map InnerVertex.right LeafVertex.right, toSimpleGraph_adj_right_map⟩
          (fun x ↦ (fullPos_right_map leaves' β' x).symm) (walkToRoot r (.inl ir))
        change dist (fullPos leaves' β' (rootVertex (.node () l r)))
            (fullPos leaves' β' ((rootVertex r).map InnerVertex.right LeafVertex.right)) +
            walkEuclidLen (fullPos leaves' β') _ = _
        rw [hstepR, rootPathEdges_node_right_inl, Finset.sum_insert (by simp),
          Finset.sum_image (by intro x _ y _ h; exact right_prod_inj h)]
        congr 1
        exact hm.trans (hih.trans (Finset.sum_congr rfl fun e _ ↦ edgeLen_right_map leaves' β' e))
    | inr lv =>
      cases lv with
      | left ll =>
        have hih := ihl leavesL βL (.inr ll)
        have hm := walkEuclidLen_map (fullPos leaves' β') (fullPos leavesL βL)
          ⟨Sum.map InnerVertex.left LeafVertex.left, toSimpleGraph_adj_left_map⟩
          (fun x ↦ (fullPos_left_map leaves' β' x).symm) (walkToRoot l (.inr ll))
        change dist (fullPos leaves' β' (rootVertex (.node () l r)))
            (fullPos leaves' β' ((rootVertex l).map InnerVertex.left LeafVertex.left)) +
            walkEuclidLen (fullPos leaves' β') _ = _
        rw [hstepL, rootPathEdges_node_left_inr, Finset.sum_insert (by simp),
          Finset.sum_image (by intro x _ y _ h; exact left_prod_inj h)]
        congr 1
        exact hm.trans (hih.trans (Finset.sum_congr rfl fun e _ ↦ edgeLen_left_map leaves' β' e))
      | right lr =>
        have hih := ihr leavesR βR (.inr lr)
        have hm := walkEuclidLen_map (fullPos leaves' β') (fullPos leavesR βR)
          ⟨Sum.map InnerVertex.right LeafVertex.right, toSimpleGraph_adj_right_map⟩
          (fun x ↦ (fullPos_right_map leaves' β' x).symm) (walkToRoot r (.inr lr))
        change dist (fullPos leaves' β' (rootVertex (.node () l r)))
            (fullPos leaves' β' ((rootVertex r).map InnerVertex.right LeafVertex.right)) +
            walkEuclidLen (fullPos leaves' β') _ = _
        rw [hstepR, rootPathEdges_node_right_inr, Finset.sum_insert (by simp),
          Finset.sum_image (by intro x _ y _ h; exact right_prod_inj h)]
        congr 1
        exact hm.trans (hih.trans (Finset.sum_congr rfl fun e _ ↦ edgeLen_right_map leaves' β' e))

private lemma walkToRoot_isPath : ∀ (t : BinaryTree Unit) (v : TreeVertex t),
    (walkToRoot t v).IsPath := by
  intro t v
  induction t with
  | nil =>
    cases v with
    | inl i => exact nomatch i
    | inr l => cases l; exact Walk.IsPath.nil
  | node u l r ihl ihr =>
    cases u
    have hmap_path : ∀ {t0 : BinaryTree Unit} (f : InnerVertex t0 → InnerVertex (.node () l r))
        (g : LeafVertex t0 → LeafVertex (.node () l r))
        (hf : Function.Injective f) (hg : Function.Injective g)
        (hrel : ∀ u' v' : TreeVertex t0, (toSimpleGraph t0).Adj u' v' →
          (toSimpleGraph (.node () l r)).Adj (Sum.map f g u') (Sum.map f g v'))
        {a b : TreeVertex t0} {w : (toSimpleGraph t0).Walk a b} (hw : w.IsPath),
        (w.map ⟨Sum.map f g, fun {x y} h ↦ hrel x y h⟩).IsPath := by
      intro t0 f g hf hg hrel a b w hw
      rw [Walk.isPath_def, Walk.support_map]
      exact hw.support_nodup.map (Function.Injective.sumMap hf hg)
    have hL_inj : Function.Injective (InnerVertex.left (l := l) (r := r)) :=
      fun _ _ h ↦ by injection h
    have hR_inj : Function.Injective (InnerVertex.right (l := l) (r := r)) :=
      fun _ _ h ↦ by injection h
    have hLl_inj : Function.Injective (LeafVertex.left (l := l) (r := r)) :=
      fun _ _ h ↦ by injection h
    have hRr_inj : Function.Injective (LeafVertex.right (l := l) (r := r)) :=
      fun _ _ h ↦ by injection h
    have hnot_root : ∀ {t0 : BinaryTree Unit} {f : InnerVertex t0 → InnerVertex (.node () l r)}
        {g : LeafVertex t0 → LeafVertex (.node () l r)}
        (hrel : ∀ u' v' : TreeVertex t0, (toSimpleGraph t0).Adj u' v' →
          (toSimpleGraph (.node () l r)).Adj (Sum.map f g u') (Sum.map f g v'))
        (hf : ∀ a, f a ≠ .root) {a b : TreeVertex t0} (w : (toSimpleGraph t0).Walk a b),
        rootVertex (.node () l r) ∉ (w.map ⟨Sum.map f g, fun {x y} h ↦ hrel x y h⟩).support := by
      intro t0 f g hrel hf a b w hmem
      rw [Walk.support_map] at hmem
      rcases List.mem_map.1 hmem with ⟨x, _, hx⟩
      rw [rootVertex_node] at hx
      cases x with
      | inl a => exact hf a (Sum.inl.inj hx)
      | inr _ => cases hx
    cases v with
    | inl iv =>
      cases iv with
      | root => exact Walk.IsPath.nil
      | left il =>
        exact Walk.IsPath.cons (hmap_path InnerVertex.left LeafVertex.left hL_inj hLl_inj
          (fun _ _ h ↦ toSimpleGraph_adj_left_map h) (ihl (.inl il)))
          (hnot_root (fun _ _ h ↦ toSimpleGraph_adj_left_map h) (fun _ h ↦ by cases h) _)
      | right ir =>
        exact Walk.IsPath.cons (hmap_path InnerVertex.right LeafVertex.right hR_inj hRr_inj
          (fun _ _ h ↦ toSimpleGraph_adj_right_map h) (ihr (.inl ir)))
          (hnot_root (fun _ _ h ↦ toSimpleGraph_adj_right_map h) (fun _ h ↦ by cases h) _)
    | inr lv =>
      cases lv with
      | left ll =>
        exact Walk.IsPath.cons (hmap_path InnerVertex.left LeafVertex.left hL_inj hLl_inj
          (fun _ _ h ↦ toSimpleGraph_adj_left_map h) (ihl (.inr ll)))
          (hnot_root (fun _ _ h ↦ toSimpleGraph_adj_left_map h) (fun _ h ↦ by cases h) _)
      | right lr =>
        exact Walk.IsPath.cons (hmap_path InnerVertex.right LeafVertex.right hR_inj hRr_inj
          (fun _ _ h ↦ toSimpleGraph_adj_right_map h) (ihr (.inr lr)))
          (hnot_root (fun _ _ h ↦ toSimpleGraph_adj_right_map h) (fun _ h ↦ by cases h) _)

/-- Euclidean depth in `toEuclideanTree t leaves β` equals the sum of edge lengths along
`rootPathEdges`. -/
theorem euclideanDepth_toEuclideanTree (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) (v : TreeVertex t) :
    (toEuclideanTree t leaves β).euclideanDepth v = ∑ e ∈ rootPathEdges v, edgeLen leaves β e := by
  have huniq :
      ((toEuclideanTree t leaves β).uniquePath (toEuclideanTree t leaves β).root v).1 =
        walkToRoot t v :=
    (toEuclideanTree t leaves β).uniquePath_eq_of_isPath (walkToRoot_isPath t v)
  rw [EuclideanRootedTree.euclideanDepth_def, EuclideanRootedTree.euclidTreeDist_def, huniq]
  exact mem_rootPathEdges_to_walkToRoot leaves β v

/-- Equivalence between `β ∈ feasibleSet leaves` and the LED property on
`toEuclideanTree t leaves β`. -/
theorem mem_feasibleSet_iff_isLEDTree (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    β ∈ feasibleSet leaves ↔ (toEuclideanTree t leaves β).IsLEDTree := by
  rw [mem_feasibleSet_iff_leafDepths, EuclideanRootedTree.isLEDTree_iff]
  constructor
  · intro h u v hu hv
    rw [toEuclideanTree_graph] at hu hv
    rcases (isLeaf_toSimpleGraph_iff u).1 hu with ⟨lu, rfl, _⟩
    rcases (isLeaf_toSimpleGraph_iff v).1 hv with ⟨lv, rfl, _⟩
    rw [euclideanDepth_toEuclideanTree, euclideanDepth_toEuclideanTree]
    exact h lu lv
  · intro h l₁ l₂
    cases t with
    | nil => cases l₁; cases l₂; rfl
    | node _ _ _ =>
      have hl₁ : isLeaf (toEuclideanTree _ leaves β).graph (Sum.inr l₁) := by
        rw [toEuclideanTree_graph]
        exact isLeaf_toSimpleGraph_of_inr l₁ (by simp)
      have hl₂ : isLeaf (toEuclideanTree _ leaves β).graph (Sum.inr l₂) := by
        rw [toEuclideanTree_graph]
        exact isLeaf_toSimpleGraph_of_inr l₂ (by simp)
      have heq := h (Sum.inr l₁) (Sum.inr l₂) hl₁ hl₂
      rwa [euclideanDepth_toEuclideanTree, euclideanDepth_toEuclideanTree] at heq

/-- Changing inner vertex placements `β₁, β₂` while fixing `t` and `leaves` preserves
hanging-type equivalence. -/
theorem toEuclideanTree_isHangingEquiv (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β₁ β₂ : InnerVertex t → EuclideanSpace ℝ (Fin n)) :
    IsHangingEquiv (toEuclideanTree t leaves β₁) (toEuclideanTree t leaves β₂) := by
  rw [isHangingEquiv_def]
  refine ⟨⟨Equiv.refl _, Iff.rfl⟩, fun v hv ↦ ?_⟩
  rw [toEuclideanTree_graph] at hv
  rcases (isLeaf_toSimpleGraph_iff v).1 hv with ⟨l, rfl, _⟩
  exact (fullPos_inr leaves β₂ l).symm

end EuclideanBridge

/-! ### 2. Left/Right Leaf-Path Incidence Structure and `phiCoef` -/

section PathIncidence

variable {t : BinaryTree Unit}

/-- The left and right leaf paths of any inner vertex `i` are disjoint. -/
theorem disjoint_leftLeafPath_rightLeafPath (i : InnerVertex t) :
    Disjoint (leftLeafPath i) (rightLeafPath i) := by
  induction t with
  | nil => exact nomatch i
  | node u l r ihl ihr =>
    cases u
    cases i with
    | root =>
      rw [leftLeafPath_def, rightLeafPath_def, leftLeafPathEdges_rootVertex_left,
        leftLeafPathEdges_rootVertex_right, Finset.disjoint_left]
      intro e heL heR
      rcases Finset.mem_insert.1 heL with rfl | heL'
      · rcases Finset.mem_insert.1 heR with heq | heR'
        · cases heq
        · rcases Finset.mem_image.1 heR' with ⟨_, _, heq⟩; cases heq
      · rcases Finset.mem_image.1 heL' with ⟨_, _, rfl⟩
        rcases Finset.mem_insert.1 heR with heq | heR'
        · cases heq
        · rcases Finset.mem_image.1 heR' with ⟨_, _, heq⟩; cases heq
    | left x =>
      rw [leftLeafPath_left, rightLeafPath_left, Finset.disjoint_left]
      intro e heL heR
      rcases Finset.mem_image.1 heL with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.1 heR with ⟨e₂, he₂, heq⟩
      obtain rfl := left_prod_inj heq
      exact Finset.disjoint_left.1 (ihl x) he₁ he₂
    | right x =>
      rw [leftLeafPath_right, rightLeafPath_right, Finset.disjoint_left]
      intro e heL heR
      rcases Finset.mem_image.1 heL with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.1 heR with ⟨e₂, he₂, heq⟩
      obtain rfl := right_prod_inj heq
      exact Finset.disjoint_left.1 (ihr x) he₁ he₂

private lemma map_left_eq_inl_left {l r : BinaryTree Unit} (z : TreeVertex l)
    (x : InnerVertex l) :
    z.map (InnerVertex.left (r := r)) (LeafVertex.left (r := r)) = Sum.inl (.left x) ↔
      z = Sum.inl x := by
  cases z with
  | inl a =>
    constructor
    · intro h; cases h; rfl
    · intro h; cases h; rfl
  | inr _ =>
    constructor <;> intro h <;> cases h

private lemma map_right_eq_inl_right {l r : BinaryTree Unit} (z : TreeVertex r)
    (x : InnerVertex r) :
    z.map (InnerVertex.right (l := l)) (LeafVertex.right (l := l)) = Sum.inl (.right x) ↔
      z = Sum.inl x := by
  cases z with
  | inl a =>
    constructor
    · intro h; cases h; rfl
    · intro h; cases h; rfl
  | inr _ =>
    constructor <;> intro h <;> cases h

private lemma map_left_ne_inl_right {l r : BinaryTree Unit} (z : TreeVertex l)
    (x : InnerVertex r) :
    z.map (InnerVertex.left (r := r)) (LeafVertex.left (r := r)) ≠ Sum.inl (.right x) := by
  cases z <;> intro h <;> cases h

private lemma map_right_ne_inl_left {l r : BinaryTree Unit} (z : TreeVertex r)
    (x : InnerVertex l) :
    z.map (InnerVertex.right (l := l)) (LeafVertex.right (l := l)) ≠ Sum.inl (.left x) := by
  cases z <;> intro h <;> cases h

private lemma mem_image_left_iff {l r : BinaryTree Unit}
    (s : Finset (TreeEdge l)) (x : InnerVertex l) (b : Bool) :
    (InnerVertex.left (r := r) x, b) ∈
        s.image (fun (p, b') ↦ (InnerVertex.left (r := r) p, b')) ↔ (x, b) ∈ s := by
  constructor
  · intro h
    rcases Finset.mem_image.1 h with ⟨⟨a, ba⟩, ha, heq⟩
    exact (left_prod_inj (r := r) (a₁ := (a, ba)) (a₂ := (x, b)) heq) ▸ ha
  · intro hx
    exact Finset.mem_image_of_mem _ hx

private lemma mem_image_right_iff {l r : BinaryTree Unit}
    (s : Finset (TreeEdge r)) (x : InnerVertex r) (b : Bool) :
    (InnerVertex.right (l := l) x, b) ∈
        s.image (fun (p, b') ↦ (InnerVertex.right (l := l) p, b')) ↔ (x, b) ∈ s := by
  constructor
  · intro h
    rcases Finset.mem_image.1 h with ⟨⟨a, ba⟩, ha, heq⟩
    exact (right_prod_inj (l := l) (a₁ := (a, ba)) (a₂ := (x, b)) heq) ▸ ha
  · intro hx
    exact Finset.mem_image_of_mem _ hx

private lemma mem_leftLeafPathEdges_node_left_inl_iff {l r : BinaryTree Unit}
    (i : InnerVertex l) (p : InnerVertex (.node () l r)) (b : Bool)
    (ih : ∀ x, (x, b) ∈ leftLeafPathEdges (Sum.inl i) ↔
      b = false ∧ ((Sum.inl i : TreeVertex l) = Sum.inl x ∨
        ∃ q : InnerVertex l, child q false = Sum.inl x ∧
          (q, false) ∈ leftLeafPathEdges (Sum.inl i))) :
    (p, b) ∈ leftLeafPathEdges (t := .node () l r) (Sum.inl (.left i)) ↔
      b = false ∧ ((Sum.inl (.left i) : TreeVertex (.node () l r)) = Sum.inl p ∨
        ∃ q : InnerVertex (.node () l r), child q false = Sum.inl p ∧
          (q, false) ∈ leftLeafPathEdges (t := .node () l r) (Sum.inl (.left i))) := by
  cases p with
  | root =>
    rw [leftLeafPathEdges_node_left_inl, Finset.mem_image]
    constructor
    · rintro ⟨_, _, heq⟩; cases heq
    · rintro ⟨_, h | ⟨q, hq, _⟩⟩
      · cases h
      · exact absurd hq (by rw [← rootVertex_node l r]; exact child_ne_rootVertex q false)
  | left x =>
    rw [leftLeafPathEdges_node_left_inl, mem_image_left_iff, ih x]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro (h | ⟨q', hq', hmem⟩)
      · cases h; exact Or.inl rfl
      · refine Or.inr ⟨.left q', ?_, Finset.mem_image_of_mem _ hmem⟩
        rw [child_left, map_left_eq_inl_left]; exact hq'
    · rintro (h | ⟨q, hq, hmem⟩)
      · cases h; exact Or.inl rfl
      · rcases Finset.mem_image.1 hmem with ⟨⟨a, _⟩, ha, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rw [child_left, map_left_eq_inl_left] at hq
        exact Or.inr ⟨a, hq, ha⟩
  | right x =>
    rw [leftLeafPathEdges_node_left_inl, Finset.mem_image]
    constructor
    · rintro ⟨_, _, heq⟩; cases heq
    · rintro ⟨_, h | ⟨q, hq, hmem⟩⟩
      · cases h
      · rcases Finset.mem_image.1 hmem with ⟨⟨_, _⟩, _, heq⟩
        obtain ⟨rfl, _⟩ := Prod.mk.inj heq
        rw [child_left] at hq; exact absurd hq (map_left_ne_inl_right _ x)

private lemma mem_leftLeafPathEdges_node_right_inl_iff {l r : BinaryTree Unit}
    (i : InnerVertex r) (p : InnerVertex (.node () l r)) (b : Bool)
    (ih : ∀ x, (x, b) ∈ leftLeafPathEdges (Sum.inl i) ↔
      b = false ∧ ((Sum.inl i : TreeVertex r) = Sum.inl x ∨
        ∃ q : InnerVertex r, child q false = Sum.inl x ∧
          (q, false) ∈ leftLeafPathEdges (Sum.inl i))) :
    (p, b) ∈ leftLeafPathEdges (t := .node () l r) (Sum.inl (.right i)) ↔
      b = false ∧ ((Sum.inl (.right i) : TreeVertex (.node () l r)) = Sum.inl p ∨
        ∃ q : InnerVertex (.node () l r), child q false = Sum.inl p ∧
          (q, false) ∈ leftLeafPathEdges (t := .node () l r) (Sum.inl (.right i))) := by
  cases p with
  | root =>
    rw [leftLeafPathEdges_node_right_inl, Finset.mem_image]
    constructor
    · rintro ⟨_, _, heq⟩; cases heq
    · rintro ⟨_, h | ⟨q, hq, _⟩⟩
      · cases h
      · exact absurd hq (by rw [← rootVertex_node l r]; exact child_ne_rootVertex q false)
  | left x =>
    rw [leftLeafPathEdges_node_right_inl, Finset.mem_image]
    constructor
    · rintro ⟨_, _, heq⟩; cases heq
    · rintro ⟨_, h | ⟨q, hq, hmem⟩⟩
      · cases h
      · rcases Finset.mem_image.1 hmem with ⟨⟨_, _⟩, _, heq⟩
        obtain ⟨rfl, _⟩ := Prod.mk.inj heq
        rw [child_right] at hq; exact absurd hq (map_right_ne_inl_left _ x)
  | right x =>
    rw [leftLeafPathEdges_node_right_inl, mem_image_right_iff, ih x]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro (h | ⟨q', hq', hmem⟩)
      · cases h; exact Or.inl rfl
      · refine Or.inr ⟨.right q', ?_, Finset.mem_image_of_mem _ hmem⟩
        rw [child_right, map_right_eq_inl_right]; exact hq'
    · rintro (h | ⟨q, hq, hmem⟩)
      · cases h; exact Or.inl rfl
      · rcases Finset.mem_image.1 hmem with ⟨⟨a, _⟩, ha, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rw [child_right, map_right_eq_inl_right] at hq
        exact Or.inr ⟨a, hq, ha⟩

/-- Structural characterization of edge membership in `leftLeafPathEdges v`: every edge turns
left (`b = false`), starting at `v = Sum.inl p` or chaining from an ancestor left edge. -/
theorem mem_leftLeafPathEdges_edge_iff :
    ∀ {t : BinaryTree Unit} (v : TreeVertex t) (p : InnerVertex t) (b : Bool),
      (p, b) ∈ leftLeafPathEdges v ↔
        b = false ∧
          (v = Sum.inl p ∨
            ∃ q : InnerVertex t, child q false = Sum.inl p ∧
              (q, false) ∈ leftLeafPathEdges v) := by
  intro t
  induction t with
  | nil => intro _ p; exact nomatch p
  | node u l r ihl ihr =>
    cases u; intro v p b
    cases v with
    | inr _ => simp
    | inl iv =>
      cases iv with
      | root =>
        cases p with
        | root =>
          rw [leftLeafPathEdges_node_root, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro (h | ⟨_, _, heq⟩)
            · exact ⟨(Prod.mk.inj h).2, Or.inl rfl⟩
            · cases heq
          · rintro ⟨rfl, _⟩; exact Or.inl rfl
        | left x =>
          rw [leftLeafPathEdges_node_root, Finset.mem_insert, mem_image_left_iff,
            or_iff_right (by intro h; cases h), ihl (rootVertex l) x b]
          refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
          · rintro (h | ⟨q', hq', hmem⟩)
            · refine Or.inr ⟨.root, ?_, Finset.mem_insert_self _ _⟩
              rw [child_false, leftChild_root, map_left_eq_inl_left]; exact h
            · refine Or.inr ⟨.left q', ?_,
                Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem)⟩
              rw [child_left, map_left_eq_inl_left]; exact hq'
          · rintro (h | ⟨q, hq, hmem⟩)
            · cases h
            · cases q with
              | root =>
                rw [child_false, leftChild_root, map_left_eq_inl_left] at hq
                exact Or.inl hq
              | left q' =>
                rw [child_left, map_left_eq_inl_left] at hq
                rw [Finset.mem_insert, mem_image_left_iff] at hmem
                exact Or.inr ⟨q', hq, hmem.resolve_left (by intro h0; cases h0)⟩
              | right _ =>
                rw [Finset.mem_insert, Finset.mem_image] at hmem
                rcases hmem with h0 | ⟨_, _, heq⟩ <;> [cases h0; cases heq]
        | right x =>
          rw [leftLeafPathEdges_node_root, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro (h | ⟨_, _, heq⟩) <;> [cases h; cases heq]
          · rintro ⟨_, h | ⟨q, hq, hmem⟩⟩
            · cases h
            · cases q with
              | root =>
                rw [child_false, leftChild_root] at hq
                exact absurd hq (map_left_ne_inl_right _ x)
              | left _ =>
                rw [child_left] at hq
                exact absurd hq (map_left_ne_inl_right _ x)
              | right _ =>
                rw [Finset.mem_insert, Finset.mem_image] at hmem
                rcases hmem with h0 | ⟨_, _, heq⟩ <;> [cases h0; cases heq]
      | left i =>
        exact mem_leftLeafPathEdges_node_left_inl_iff i p b (fun x ↦ ihl (Sum.inl i) x b)
      | right i =>
        exact mem_leftLeafPathEdges_node_right_inl_iff i p b (fun x ↦ ihr (Sum.inl i) x b)

private lemma not_mem_leftLeafPathEdges_true {t : BinaryTree Unit} (v : TreeVertex t)
    (k : InnerVertex t) : (k, true) ∉ leftLeafPathEdges v := fun h ↦
  absurd ((mem_leftLeafPathEdges_edge_iff v k true).1 h).1 (by decide)

/-- Incidence coefficient of edge `e` in the `i`-th constraint `φ_i(z)` of the convex
relaxation (`1` on `leftLeafPath i`, `-1` on `rightLeafPath i`, `0` otherwise). -/
noncomputable def phiCoef {t : BinaryTree Unit} (i : InnerVertex t) (e : TreeEdge t) : ℝ :=
  if e ∈ leftLeafPath i then 1 else if e ∈ rightLeafPath i then -1 else 0

/-- Definitional unfolding of `phiCoef`. -/
theorem phiCoef_def {t : BinaryTree Unit} (i : InnerVertex t) (e : TreeEdge t) :
    phiCoef i e = if e ∈ leftLeafPath i then 1 else if e ∈ rightLeafPath i then -1 else 0 := rfl

/-- `phiCoef i e = 1` when `e ∈ leftLeafPath i`. -/
theorem phiCoef_eq_one_of_mem_left {t : BinaryTree Unit} {i : InnerVertex t} {e : TreeEdge t}
    (h : e ∈ leftLeafPath i) : phiCoef i e = 1 := by
  simp [phiCoef_def, h]

/-- `phiCoef i e = -1` when `e ∈ rightLeafPath i`. -/
theorem phiCoef_eq_neg_one_of_mem_right {t : BinaryTree Unit} {i : InnerVertex t}
    {e : TreeEdge t} (h : e ∈ rightLeafPath i) : phiCoef i e = -1 := by
  have hnot : e ∉ leftLeafPath i :=
    Finset.disjoint_right.1 (disjoint_leftLeafPath_rightLeafPath i) h
  simp [phiCoef_def, hnot, h]

/-- `phiCoef i e = 0` when `e` lies on neither `leftLeafPath i` nor `rightLeafPath i`. -/
theorem phiCoef_eq_zero_of_not_mem {t : BinaryTree Unit} {i : InnerVertex t} {e : TreeEdge t}
    (hL : e ∉ leftLeafPath i) (hR : e ∉ rightLeafPath i) : phiCoef i e = 0 := by
  simp [phiCoef_def, hL, hR]

/-- Linear constraint sum identity: `∑ e, phiCoef i e * z e` equals the constraint
`φ_i(z) = ∑ e ∈ leftLeafPath i, z e - ∑ e ∈ rightLeafPath i, z e`. -/
theorem sum_phiCoef_mul {t : BinaryTree Unit} (i : InnerVertex t) (z : TreeEdge t → ℝ) :
    (∑ e : TreeEdge t, phiCoef i e * z e) =
      (∑ e ∈ leftLeafPath i, z e) - ∑ e ∈ rightLeafPath i, z e := by
  have hpt : ∀ e : TreeEdge t,
      phiCoef i e * z e =
        (if e ∈ leftLeafPath i then z e else 0) -
          (if e ∈ rightLeafPath i then z e else 0) := by
    intro e
    by_cases hL : e ∈ leftLeafPath i
    · have hR : e ∉ rightLeafPath i :=
        Finset.disjoint_left.1 (disjoint_leftLeafPath_rightLeafPath i) hL
      rw [phiCoef_eq_one_of_mem_left hL]
      simp [hL, hR]
    · by_cases hR : e ∈ rightLeafPath i
      · rw [phiCoef_eq_neg_one_of_mem_right hR]
        simp [hL, hR]
      · rw [phiCoef_eq_zero_of_not_mem hL hR]
        simp [hL, hR]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]

/-- Incidence coefficient of `(k, true)` in its own constraint `k` is `-1`. -/
theorem phiCoef_self_true {t : BinaryTree Unit} (k : InnerVertex t) :
    phiCoef k (k, true) = -1 :=
  phiCoef_eq_neg_one_of_mem_right (by rw [rightLeafPath_def]; exact Finset.mem_insert_self _ _)

/-- Incidence coefficient of `(k, true)` in any other constraint `i ≠ k` is `0`. -/
theorem phiCoef_ne_true {t : BinaryTree Unit} {i k : InnerVertex t} (hne : i ≠ k) :
    phiCoef i (k, true) = 0 := by
  refine phiCoef_eq_zero_of_not_mem ?_ ?_
  · rw [leftLeafPath_def, Finset.mem_insert]
    rintro (h | h)
    · cases h
    · exact not_mem_leftLeafPathEdges_true _ k h
  · rw [rightLeafPath_def, Finset.mem_insert]
    rintro (h | h)
    · exact hne (Prod.mk.inj h).1.symm
    · exact not_mem_leftLeafPathEdges_true _ k h

/-- Combined incidence formula `phiCoef i (k, true) = if i = k then -1 else 0`. -/
theorem phiCoef_true_eq {t : BinaryTree Unit} (i k : InnerVertex t) :
    phiCoef i (k, true) = if i = k then -1 else 0 := by
  split_ifs with h
  · subst h; exact phiCoef_self_true i
  · exact phiCoef_ne_true h

/-- Incidence coefficient of `(.root, false)` in the `.root` constraint is `1`. -/
theorem phiCoef_root_false {l r : BinaryTree Unit} :
    phiCoef (.root : InnerVertex (.node () l r)) (.root, false) = 1 :=
  phiCoef_eq_one_of_mem_left (by rw [leftLeafPath_def]; exact Finset.mem_insert_self _ _)

/-- Incidence coefficient of `(.root, false)` in any non-root constraint `i ≠ .root` is `0`. -/
theorem phiCoef_ne_root_false {l r : BinaryTree Unit} {i : InnerVertex (.node () l r)}
    (hne : i ≠ .root) : phiCoef i (.root, false) = 0 := by
  refine phiCoef_eq_zero_of_not_mem ?_ ?_
  · rw [leftLeafPath_def, Finset.mem_insert]
    rintro (h | h)
    · exact hne (Prod.mk.inj h).1.symm
    · obtain ⟨_, h'⟩ := (mem_leftLeafPathEdges_edge_iff _ _ _).1 h
      rcases h' with hch | ⟨q, hch, _⟩
      · rw [← child_false, ← rootVertex_node l r] at hch
        exact child_ne_rootVertex i false hch
      · rw [← rootVertex_node l r] at hch
        exact child_ne_rootVertex q false hch
  · rw [rightLeafPath_def, Finset.mem_insert]
    rintro (h | h)
    · cases h
    · obtain ⟨_, h'⟩ := (mem_leftLeafPathEdges_edge_iff _ _ _).1 h
      rcases h' with hch | ⟨q, hch, _⟩
      · rw [← child_true, ← rootVertex_node l r] at hch
        exact child_ne_rootVertex i true hch
      · rw [← rootVertex_node l r] at hch
        exact child_ne_rootVertex q false hch

/-- Sum of root-edge coefficients vanishes in every constraint, yielding `y_{r_L} + y_{r_R} = 2`. -/
theorem phiCoef_root_false_add_true {l r : BinaryTree Unit} (i : InnerVertex (.node () l r)) :
    phiCoef i (.root, false) + phiCoef i (.root, true) = 0 := by
  by_cases hi : i = .root
  · subst hi
    rw [phiCoef_root_false, phiCoef_self_true]
    ring
  · rw [phiCoef_ne_root_false hi, phiCoef_ne_true hi, add_zero]

private lemma mem_leftLeafPathEdges_child_false_iff {t : BinaryTree Unit}
    {p c : InnerVertex t} {b : Bool} (hch : child p b = Sum.inl c)
    {v : TreeVertex t} (hv : v ≠ Sum.inl c) :
    (c, false) ∈ leftLeafPathEdges v ↔ (p, b) ∈ leftLeafPathEdges v := by
  constructor
  · intro hc
    obtain ⟨_, hc'⟩ := (mem_leftLeafPathEdges_edge_iff v c false).1 hc
    rcases hc' with rfl | ⟨q, hq_ch, hq_mem⟩
    · exact absurd rfl hv
    · obtain ⟨rfl, rfl⟩ := child_eq_iff.1 (hq_ch.trans hch.symm)
      exact hq_mem
  · intro hp
    obtain ⟨hb, _⟩ := (mem_leftLeafPathEdges_edge_iff v p b).1 hp
    subst hb
    exact (mem_leftLeafPathEdges_edge_iff v c false).2 ⟨rfl, Or.inr ⟨p, hch, hp⟩⟩

private lemma not_mem_leftLeafPathEdges_child_of_lt {t : BinaryTree Unit}
    {p c : InnerVertex t} (b b' : Bool) (hlt : innerDepth p < innerDepth c) :
    (p, b) ∉ leftLeafPathEdges (child c b') := by
  intro hmem
  cases hch : child c b' with
  | inr _ => rw [hch] at hmem; simp at hmem
  | inl j =>
    rw [hch] at hmem
    have hj := innerDepth_lt_of_child_eq_inl c b' j hch
    have hle := leftLeafPathEdges_innerDepth_le hmem j rfl
    dsimp only at hle
    omega

/-- Incidence propagation from parent edge `(p, b)` to left child edge `(c, false)` when
`child p b = Sum.inl c`. -/
theorem phiCoef_child_false {t : BinaryTree Unit} {p c : InnerVertex t} {b : Bool}
    (hch : child p b = Sum.inl c) (i : InnerVertex t) :
    phiCoef i (c, false) = phiCoef i (p, b) + if i = c then 1 else 0 := by
  by_cases hic : i = c
  · subst hic
    have h1 : phiCoef i (i, false) = 1 :=
      phiCoef_eq_one_of_mem_left (by rw [leftLeafPath_def]; exact Finset.mem_insert_self _ _)
    have hlt : innerDepth p < innerDepth i := innerDepth_lt_of_child_eq_inl p b i hch
    have hne : p ≠ i := fun heq ↦ Nat.lt_irrefl _ (heq ▸ hlt)
    have hnotL : (p, b) ∉ leftLeafPath i := by
      rw [leftLeafPath_def, Finset.mem_insert]
      rintro (h | h)
      · exact hne (Prod.mk.inj h).1
      · rw [← child_false] at h
        exact not_mem_leftLeafPathEdges_child_of_lt b false hlt h
    have hnotR : (p, b) ∉ rightLeafPath i := by
      rw [rightLeafPath_def, Finset.mem_insert]
      rintro (h | h)
      · exact hne (Prod.mk.inj h).1
      · rw [← child_true] at h
        exact not_mem_leftLeafPathEdges_child_of_lt b true hlt h
    rw [h1, phiCoef_eq_zero_of_not_mem hnotL hnotR]
    simp
  · have hL : (c, false) ∈ leftLeafPath i ↔ (p, b) ∈ leftLeafPath i := by
      rw [leftLeafPath_def, Finset.mem_insert, Finset.mem_insert]
      by_cases hlc : leftChild i = Sum.inl c
      · have hceq : child i false = child p b := by rw [child_false, hlc, hch]
        obtain ⟨rfl, rfl⟩ := child_eq_iff.1 hceq
        have hmemc : (c, false) ∈ leftLeafPathEdges (leftChild i) := by
          rw [hlc]
          exact (mem_leftLeafPathEdges_edge_iff _ _ _).2 ⟨rfl, Or.inl rfl⟩
        simp [hmemc]
      · have hne1 : (c, false) ≠ (i, false) := fun h ↦ hic (Prod.mk.inj h).1.symm
        have hne2 : (p, b) ≠ (i, false) := by
          intro h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          rw [← child_false, hch] at hlc
          exact hlc rfl
        simp only [hne1, hne2, false_or]
        exact mem_leftLeafPathEdges_child_false_iff hch hlc
    have hR : (c, false) ∈ rightLeafPath i ↔ (p, b) ∈ rightLeafPath i := by
      rw [rightLeafPath_def, Finset.mem_insert, Finset.mem_insert]
      by_cases hrc : rightChild i = Sum.inl c
      · have hceq : child i true = child p b := by rw [child_true, hrc, hch]
        obtain ⟨rfl, rfl⟩ := child_eq_iff.1 hceq
        have hmemc : (c, false) ∈ leftLeafPathEdges (rightChild i) := by
          rw [hrc]
          exact (mem_leftLeafPathEdges_edge_iff _ _ _).2 ⟨rfl, Or.inl rfl⟩
        simp [hmemc]
      · have hne2 : (p, b) ≠ (i, true) := by
          intro h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          rw [← child_true, hch] at hrc
          exact hrc rfl
        simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, hne2, false_or]
        exact mem_leftLeafPathEdges_child_false_iff hch hrc
    simp only [phiCoef_def, hL, hR, hic, ↓reduceIte, add_zero]

/-- Sum of child-edge incidence coefficients equals the parent-edge coefficient when
`child p b = Sum.inl c`, yielding `y_{c_L} + y_{c_R} = y_{c_U} + 1`. -/
theorem phiCoef_child_false_add_true {t : BinaryTree Unit} {p c : InnerVertex t} {b : Bool}
    (hch : child p b = Sum.inl c) (i : InnerVertex t) :
    phiCoef i (c, false) + phiCoef i (c, true) = phiCoef i (p, b) := by
  rw [phiCoef_child_false hch i, phiCoef_true_eq i c]
  split_ifs <;> ring

end PathIncidence

end Papers.arxiv_2408_11385
