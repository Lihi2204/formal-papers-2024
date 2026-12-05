module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isolde Adler, Eva Fluck, "Monotonicity of
   the cops and robber game for bounded depth treewidth", arXiv:2402.09139 (v1),
   https://arxiv.org/abs/2402.09139. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.PreTreeEquivalence
public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.Monotonicity
public import Papers.arxiv_2402_09139.PreTreeDecomp
public import Papers.arxiv_2402_09139.EdgeCopGame

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Bounded-Depth Treewidth, Exact Pre-Tree Decompositions, and Monotone Cop-Win

Formalizes `\label{lem:tw-ptw}` and the constructive forward direction of `\label{lem:moncr-vs-tkq}`
from `arXiv:2402.09139v1`, with the leaf-adjustment discrepancy (`adjustedBags`) and `1 ≤ k`,
`1 ≤ q` boundary witnesses (`⊥ : SimpleGraph (Fin 1)`).

## Main declarations

* `adjustedBags`, `isTreeDecompositionOfDepthLe_of_isExactPreTreeDecomp`,
  `exists_isExactPreTreeDecomp_of_isTreeDecompositionOfDepthLe`,
  `hasBoundedDepthTreewidth_iff_exists_isExactPreTreeDecomp`: `\label{lem:tw-ptw}` equivalence.
* `not_isTreeDecomposition_if_only_root_children_adjusted`: discrepancy witness for non-root
  leaves.
* `isMonVertexPlacementCopWin_of_hasBoundedDepthTreewidth`,
  `isMonEdgeCopWin_loopClosure_of_hasBoundedDepthTreewidth`,
  `isMonEdgeCopWin_ofSimpleGraph_of_hasBoundedDepthTreewidth`:
  constructive `\label{lem:moncr-vs-tkq}`.
* `isMonEdgeCopWin_ofSimpleGraph_bot_fin1_zero_left`,
  `isMonEdgeCopWin_ofSimpleGraph_bot_fin1_zero_right`,
  `not_hasBoundedDepthTreewidth_bot_fin1_zero_left`,
  `not_hasBoundedDepthTreewidth_bot_fin1_zero_right`: `1 ≤ k`, `1 ≤ q` boundary witnesses.
-/

public section

namespace Papers.arxiv_2402_09139

open Set SimpleGraph
open scoped Graph Sym2

/-! ### 1. Exact Pre-Tree Decomposition to Bounded-Depth Tree Decomposition (`lem:tw-ptw`) -/

/-- Adjusted bags for `\label{lem:tw-ptw}`: replaces every non-root leaf bag whose incoming cone
is a singleton self-loop `{s(v, v)}` by `{v}`, and keeps all other bags unchanged. -/
abbrev adjustedBags {V I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) (γ : I → I → Set (Sym2 V)) (t : I) : Set V :=
  SimpleGraph.PlacementCopRobber.adjustedBags hT r β_bag γ t

theorem adjustedBags_def {V I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) (γ : I → I → Set (Sym2 V)) (t : I) :
    adjustedBags hT r β_bag γ t =
      {w : V | (IsNonRootLeaf hT r t ∧ γ (hT.treeParent r t) t = {s(w, w)}) ∨
        (¬ (IsNonRootLeaf hT r t ∧ ∃ v : V, γ (hT.treeParent r t) t = {s(v, v)}) ∧
          w ∈ β_bag t)} := SimpleGraph.PlacementCopRobber.adjustedBags_def hT r β_bag γ t

theorem mem_adjustedBags_iff {V I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    {β_bag : I → Set V} {γ : I → I → Set (Sym2 V)} {t : I} {w : V} :
    w ∈ adjustedBags hT r β_bag γ t ↔
      (IsNonRootLeaf hT r t ∧ γ (hT.treeParent r t) t = {s(w, w)}) ∨
        (¬ (IsNonRootLeaf hT r t ∧ ∃ v : V, γ (hT.treeParent r t) t = {s(v, v)}) ∧
          w ∈ β_bag t) := SimpleGraph.PlacementCopRobber.mem_adjustedBags_iff

theorem adjustedBags_eq_singleton {V I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    {β_bag : I → Set V} {γ : I → I → Set (Sym2 V)} {t : I} {v : V}
    (hleaf : IsNonRootLeaf hT r t) (hγ : γ (hT.treeParent r t) t = {s(v, v)}) :
    adjustedBags hT r β_bag γ t = {v} :=
  SimpleGraph.PlacementCopRobber.adjustedBags_eq_singleton hleaf hγ

theorem adjustedBags_eq_self {V I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    {β_bag : I → Set V} {γ : I → I → Set (Sym2 V)} {t : I}
    (hno : ¬ (IsNonRootLeaf hT r t ∧ ∃ v : V, γ (hT.treeParent r t) t = {s(v, v)})) :
    adjustedBags hT r β_bag γ t = β_bag t := SimpleGraph.PlacementCopRobber.adjustedBags_eq_self hno

/-- An exact pre-tree decomposition of `loopClosure G` indexed by a finite tree forces `V` to be
finite. -/
theorem finite_of_isExactPreTreeDecomp {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V}
    {γ : I → I → Set (Sym2 V)} (hEx : IsExactPreTreeDecomp (loopClosure G) hT r β_bag γ) :
    Finite V := SimpleGraph.PlacementCopRobber.finite_of_isExactPreTreeDecomp hEx

/-- Forward direction of `\label{lem:tw-ptw}`: for `k, q ≥ 1`, every exact pre-tree decomposition
of `loopClosure G` of width `≤ k - 1` and depth `≤ q` induces a `(k, q)`-bounded-depth tree
decomposition of `G` via `adjustedBags`. -/
theorem isTreeDecompositionOfDepthLe_of_isExactPreTreeDecomp {V I : Type*} [Finite I]
    {G : SimpleGraph V} {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V}
    {γ : I → I → Set (Sym2 V)} {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hEx : IsExactPreTreeDecomp (loopClosure G) hT r β_bag γ)
    (hw : HasPreTdWidthLe β_bag k) (hd : HasPreTdDepthLe hT r β_bag q) :
    G.IsTreeDecompositionOfDepthLe hT r (adjustedBags hT r β_bag γ) k q :=
  SimpleGraph.PlacementCopRobber.isTreeDecompositionOfDepthLe_of_isExactPreTreeDecomp hk hq hEx hw
    hd

/-- Source discrepancy witness for `\label{lem:tw-ptw}`: on `⊥ : SimpleGraph (Fin 1)` with
`T = pathGraph 3` rooted at `0`, adjusting only non-root leaves whose parent is the root `0` leaves
all bags empty and fails vertex coverage, whereas `adjustedBags` adjusts the leaf `2`. -/
theorem not_isTreeDecomposition_if_only_root_children_adjusted :
    ∃ (T : SimpleGraph (Fin 3)) (hT : T.IsTree) (β_bag : Fin 3 → Set (Fin 1))
      (γ : Fin 3 → Fin 3 → Set (Sym2 (Fin 1))),
      IsExactPreTreeDecomp (loopClosure (⊥ : SimpleGraph (Fin 1))) hT 0 β_bag γ ∧
        HasPreTdWidthLe β_bag 1 ∧ HasPreTdDepthLe hT 0 β_bag 1 ∧
        let β_rootOnly : Fin 3 → Set (Fin 1) := fun t ↦
          {w : Fin 1 | (IsNonRootLeaf hT 0 t ∧ hT.treeParent 0 t = 0 ∧
              γ (hT.treeParent 0 t) t = {s(w, w)}) ∨
            (¬ (IsNonRootLeaf hT 0 t ∧ hT.treeParent 0 t = 0 ∧
              ∃ v : Fin 1, γ (hT.treeParent 0 t) t = {s(v, v)}) ∧ w ∈ β_bag t)}
        ¬ (⊥ : SimpleGraph (Fin 1)).IsTreeDecomposition T β_rootOnly := by
  let H := loopClosure (⊥ : SimpleGraph (Fin 1))
  let T : SimpleGraph (Fin 3) := pathGraph 3
  have hT : T.IsTree := isTree_pathGraph_add_one 2
  let e₀ : Sym2 (Fin 1) := s(0, 0)
  have heH : E(H) = {e₀} := by
    ext e; induction e using Sym2.ind with | _ x y => fin_cases x; fin_cases y; simp [H, e₀]
  have hp01 : hT.IsChild 0 0 1 :=
    (hT.isChild_def 0 0 1).mpr ⟨by simp [T, pathGraph_adj], hT.isAncestor_root 0 1⟩
  have h02 : hT.IsAncestor 0 1 2 := by
    have hp : (Walk.cons hp01.adj (Walk.cons (by simp [T, pathGraph_adj] : T.Adj 1 2)
        (.nil : T.Walk 2 2))).IsPath :=
      Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp))
        (by rw [Walk.support_cons, Walk.support_nil]; simp)
    rw [hT.isAncestor_def, ← hT.uniquePath_eq_of_isPath hp]; simp
  have hp12 : hT.IsChild 0 1 2 := ⟨by simp [T, pathGraph_adj], h02⟩
  have hpar1 : hT.treeParent 0 1 = 0 := hT.isAncestor_treeParent_of_isChild hp01
  have hpar2 : hT.treeParent 0 2 = 1 := hT.isAncestor_treeParent_of_isChild hp12
  have hleaf2 : IsNonRootLeaf hT 0 2 := by
    refine isNonRootLeaf_iff_forall_not_isChild.mpr ⟨by decide, fun c hc ↦ ?_⟩
    have hpar := hT.isAncestor_treeParent_of_isChild hc
    match c with
    | ⟨0, _⟩ => exact hc.ne_root rfl
    | ⟨1, _⟩ =>
      rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, hpar1] at hpar
      exact absurd hpar (by decide)
    | ⟨2, _⟩ => exact hc.ne rfl
  have hleaf_iff : ∀ x : Fin 3, IsNonRootLeaf hT 0 x ↔ x = 2 := fun x ↦ by
    fin_cases x
    · exact iff_of_false (not_isNonRootLeaf_root hT 0) (by decide)
    · exact iff_of_false (fun h ↦ h.not_isChild hp12) (by decide)
    · exact iff_of_true hleaf2 rfl
  let γ : Fin 3 → Fin 3 → Set (Sym2 (Fin 1)) := fun u v ↦
    match u, v with | 0, 1 => {e₀} | 1, 2 => {e₀} | _, _ => ∅
  let β_bag : Fin 3 → Set (Fin 1) := fun _ ↦ ∅
  have hbd : ∀ t : Fin 3, nodePartBoundary H hT 0 γ t = ∅ := fun t ↦ by
    ext v; simp [H]
  have hEx : IsExactPreTreeDecomp H hT 0 β_bag γ := by
    rw [isExactPreTreeDecomp_iff]
    refine ⟨⟨rfl, ?_, ?_, ?_,
        fun t v (hv : v ∈ nodePartBoundary H hT 0 γ t) ↦ (hbd t ▸ hv).elim, ?_⟩, ?_,
      fun t ↦ (hbd t).symm⟩
    · intro C
      have hEC : E(C.1) = {e₀} := by
        ext e; refine ⟨fun he ↦ heH ▸ C.property.le.edgeSet_mono he, fun he ↦ ?_⟩
        rw [mem_singleton_iff.mp he]; obtain ⟨v, hv⟩ := C.property.nonempty
        exact C.property.isClosedSubgraph.closed (by simp [H, e₀]) (Subsingleton.elim v 0 ▸ hv)
      exact ⟨1, hp01, by simp [γ, hEC]⟩
    · intro ℓ hℓ; obtain rfl := (hleaf_iff ℓ).mp hℓ
      rw [hpar2]; exact ⟨by simp [γ], finite_singleton _⟩
    · intro t; fin_cases t
      · change IsNodeConePartition H hT 0 γ 0
        rw [isNodeConePartition_of_not_isNonRootLeaf (not_isNonRootLeaf_root hT 0)]
        have hnb : T.neighborSet 0 = {1} := by ext u; fin_cases u <;> simp [T, pathGraph_adj]
        rw [hnb, biUnion_singleton]; exact ⟨fun u hu ↦ by simp [mem_singleton_iff.mp hu, γ, heH],
          pairwiseDisjoint_singleton _ _, by simp [γ, heH]⟩
      · change IsNodeConePartition H hT 0 γ 1
        rw [isNodeConePartition_of_not_isNonRootLeaf (fun h ↦ h.not_isChild hp12)]
        have hnb : T.neighborSet 1 = {0, 2} := by ext u; fin_cases u <;> simp [T, pathGraph_adj]
        rw [hnb, biUnion_insert, biUnion_singleton]
        refine ⟨fun u hu ↦ by rcases hu with rfl | rfl <;> simp [γ, heH], ?_, by simp [γ, heH]⟩
        intro u hu v hv huv; rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          first | exact (huv rfl).elim | simp [Function.onFun, γ]
      · change IsNodeConePartition H hT 0 γ 2
        rw [isNodeConePartition_of_isNonRootLeaf hleaf2, hpar2]; simp [γ]
    · intro s t hadj; fin_cases s <;> fin_cases t <;> simp [T, pathGraph_adj] at hadj <;> simp [γ]
    · intro s t hadj
      fin_cases s <;> fin_cases t <;> simp [T, pathGraph_adj] at hadj <;> simp [γ, heH]
  refine ⟨T, hT, β_bag, γ, hEx, hasPreTdWidthLe_iff.mpr fun _ ↦ ⟨finite_empty, by simp [β_bag]⟩,
    hasPreTdDepthLe_iff.mpr fun t ↦ ?_, fun hTD ↦ ?_⟩
  · have hU : (⋃ s ∈ {s : Fin 3 | hT.IsAncestor 0 s t}, β_bag s) = ∅ := by ext; simp [β_bag]
    rw [hEx.preTdNodeDepth_eq_ncard_iUnion t, hU, ncard_empty]; exact Nat.zero_le 1
  · obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex 0; dsimp only [mem_ofPred_eq] at ht
    rcases ht with ⟨hleaf, hpar, _⟩ | ⟨_, hmem⟩
    · obtain rfl := (hleaf_iff t).mp hleaf; rw [hpar2] at hpar; simp at hpar
    · exact hmem

/-! ### 2. Transport Lemmas and Backward Direction of `lem:tw-ptw` -/

/-- Transport `IsPreTreeDecomp` along a tree isomorphism `e : T' ≃g T`. -/
theorem IsPreTreeDecomp.comap_treeIso {V β I J : Type*} {H : Graph V β} {T : SimpleGraph I}
    {T' : SimpleGraph J} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) (e : T' ≃g T) :
    IsPreTreeDecomp H (e.isTree_iff.mpr hT) (e.symm r) (β_bag ∘ e)
      (fun s' t' ↦ γ (e s') (e t')) :=
  SimpleGraph.PlacementCopRobber.IsPreTreeDecomp.comap_treeIso hP e

/-- Transport `IsExactPreTreeDecomp` along a tree isomorphism `e : T' ≃g T`. -/
theorem IsExactPreTreeDecomp.comap_treeIso {V β I J : Type*} {H : Graph V β} {T : SimpleGraph I}
    {T' : SimpleGraph J} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hEx : IsExactPreTreeDecomp H hT r β_bag γ) (e : T' ≃g T) :
    IsExactPreTreeDecomp H (e.isTree_iff.mpr hT) (e.symm r) (β_bag ∘ e)
      (fun s' t' ↦ γ (e s') (e t')) :=
  SimpleGraph.PlacementCopRobber.IsExactPreTreeDecomp.comap_treeIso hEx e

/-- Transport `HasPreTdWidthLe` along any reindexing map. -/
theorem HasPreTdWidthLe.comap {I J V : Type*} {β_bag : I → Set V} {k : ℕ}
    (hw : HasPreTdWidthLe β_bag k) (f : J → I) : HasPreTdWidthLe (β_bag ∘ f) k :=
  SimpleGraph.PlacementCopRobber.HasPreTdWidthLe.comap hw f

/-- Transport `HasPreTdDepthLe` along a tree isomorphism `e : T' ≃g T`. -/
theorem HasPreTdDepthLe.comap_treeIso {I J V : Type*} {T : SimpleGraph I} {T' : SimpleGraph J}
    {hT : T.IsTree} {r : I} {β_bag : I → Set V} {q : ℕ}
    (hd : HasPreTdDepthLe hT r β_bag q) (e : T' ≃g T) :
    HasPreTdDepthLe (e.isTree_iff.mpr hT) (e.symm r) (β_bag ∘ e) q :=
  SimpleGraph.PlacementCopRobber.HasPreTdDepthLe.comap_treeIso hd e

/-- Backward direction of `\label{lem:tw-ptw}`: every `(k, q)`-bounded-depth tree decomposition
of `G` yields an exact pre-tree decomposition of `loopClosure G` of width `≤ k - 1` and depth
`≤ q`. -/
theorem exists_isExactPreTreeDecomp_of_isTreeDecompositionOfDepthLe {V I : Type*} [Finite V]
    [Finite I] {G : SimpleGraph V} {T : SimpleGraph I} {hT : T.IsTree} {r : I} {X : I → Set V}
    {k q : ℕ} (hTD : G.IsTreeDecompositionOfDepthLe hT r X k q) :
    ∃ (n : ℕ) (T' : SimpleGraph (Fin n)) (hT' : T'.IsTree) (r' : Fin n)
      (β' : Fin n → Set V) (γ' : Fin n → Fin n → Set (Sym2 V)),
      IsExactPreTreeDecomp (loopClosure G) hT' r' β' γ' ∧
        HasPreTdWidthLe β' k ∧ HasPreTdDepthLe hT' r' β' q :=
  SimpleGraph.PlacementCopRobber.exists_isExactPreTreeDecomp_of_isTreeDecompositionOfDepthLe hTD

/-- Full equivalence of `\label{lem:tw-ptw}` for `k, q ≥ 1` on finite simple graphs. -/
theorem hasBoundedDepthTreewidth_iff_exists_isExactPreTreeDecomp {V : Type*} [Finite V]
    {G : SimpleGraph V} {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    G.HasBoundedDepthTreewidth k q ↔
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n)
        (β_bag : Fin n → Set V) (γ : Fin n → Fin n → Set (Sym2 V)),
        IsExactPreTreeDecomp (loopClosure G) hT r β_bag γ ∧
          HasPreTdWidthLe β_bag k ∧ HasPreTdDepthLe hT r β_bag q :=
  SimpleGraph.PlacementCopRobber.hasBoundedDepthTreewidth_iff_exists_isExactPreTreeDecomp hk hq

/-! ### 3. Constructive `lem:moncr-vs-tkq` and Boundary Counterexamples -/

/-- Constructive forward direction of `\label{lem:moncr-vs-tkq}` for all `k, q : ℕ`: bounded-depth
treewidth implies monotone cop-win in the vertex-robber placement game. -/
theorem isMonVertexPlacementCopWin_of_hasBoundedDepthTreewidth {V : Type*} {G : SimpleGraph V}
    {k q : ℕ} (h : G.HasBoundedDepthTreewidth k q) : G.IsMonVertexPlacementCopWin k q :=
  SimpleGraph.isMonVertexPlacementCopWin_of_hasBoundedDepthTreewidth h

/-- Constructive forward direction of `\label{lem:moncr-vs-tkq}` in `loopClosure G`. -/
theorem isMonEdgeCopWin_loopClosure_of_hasBoundedDepthTreewidth {V : Type*} {G : SimpleGraph V}
    {k q : ℕ} (h : G.HasBoundedDepthTreewidth k q) : IsMonEdgeCopWin (loopClosure G) k q :=
  SimpleGraph.PlacementCopRobber.isMonEdgeCopWin_loopClosure_of_hasBoundedDepthTreewidth h

/-- Constructive forward direction of `\label{lem:moncr-vs-tkq}` in `Graph.ofSimpleGraph G`. -/
theorem isMonEdgeCopWin_ofSimpleGraph_of_hasBoundedDepthTreewidth {V : Type*} {G : SimpleGraph V}
    {k q : ℕ} (h : G.HasBoundedDepthTreewidth k q) : IsMonEdgeCopWin (Graph.ofSimpleGraph G) k q :=
  isMonEdgeCopWin_ofSimpleGraph_of_loopClosure G k q
    (isMonEdgeCopWin_loopClosure_of_hasBoundedDepthTreewidth h)

/-- Boundary witness for `\label{lem:moncr-vs-tkq}`: `⊥ : SimpleGraph (Fin 1)` is
`(0, 1)`-monotone-edge-cop-win because it has no simple edges. -/
theorem isMonEdgeCopWin_ofSimpleGraph_bot_fin1_zero_left :
    IsMonEdgeCopWin (Graph.ofSimpleGraph (⊥ : SimpleGraph (Fin 1))) 0 1 :=
  isMonEdgeCopWin_of_edgeSet_eq_empty (by simp) 0 1

/-- Boundary witness for `\label{lem:moncr-vs-tkq}`: `⊥ : SimpleGraph (Fin 1)` is
`(1, 0)`-monotone-edge-cop-win because it has no simple edges. -/
theorem isMonEdgeCopWin_ofSimpleGraph_bot_fin1_zero_right :
    IsMonEdgeCopWin (Graph.ofSimpleGraph (⊥ : SimpleGraph (Fin 1))) 1 0 :=
  isMonEdgeCopWin_of_edgeSet_eq_empty (by simp) 1 0

/-- `⊥ : SimpleGraph (Fin 1)` does not have `(0, 1)`-bounded-depth treewidth. -/
theorem not_hasBoundedDepthTreewidth_bot_fin1_zero_left :
    ¬ (⊥ : SimpleGraph (Fin 1)).HasBoundedDepthTreewidth 0 1 := by
  rw [hasBoundedDepthTreewidth_zero_left_iff]; exact not_isEmpty_of_nonempty _

/-- `⊥ : SimpleGraph (Fin 1)` does not have `(1, 0)`-bounded-depth treewidth. -/
theorem not_hasBoundedDepthTreewidth_bot_fin1_zero_right :
    ¬ (⊥ : SimpleGraph (Fin 1)).HasBoundedDepthTreewidth 1 0 := by
  rw [hasBoundedDepthTreewidth_zero_right_iff]; exact not_isEmpty_of_nonempty _

end Papers.arxiv_2402_09139
