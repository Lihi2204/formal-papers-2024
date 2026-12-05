module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, "Forbidden paths and
   cycles in the undirected underlying graph of a 2-quasi best match graph", arXiv:2408.09997v1,
   https://arxiv.org/abs/2408.09997v1, DOI: https://doi.org/10.13140/RG.2.2.17623.69282. Original
   paper copyright (c) 2022 Annachiara Korchmaros (arXiv posting 2024), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09997.Phylogeny
public import Papers.arxiv_2408_09997.PathCases

import Mathlib.Tactic.FinCases

/-!
# Phylogenetic Tree Witnesses for `P₅`, `P₄`, and `P₃` `2-qBMG`s

Explicit rooted phylogenetic trees, parity leaf colorings, and sink-truncation maps explaining the
`P₅`, `P₄`, and `P₃` `2-qBMG` (and `2-BMG`) examples in Section 3 of Annachiara Korchmaros,
*Forbidden paths and cycles in the undirected underlying graph of a 2-quasi best match graph*
(`arXiv:2408.09997v1`), proved under standard Lean axioms:

1. **Five-leaf phylogenetic tree for all six `P₅` `2-qBMG`s**: the 8-vertex tree `p5Tree` rooted
   at `0`, proofs `p5Tree_isTree` and `isPhylogeneticRootedTree_p5Tree`, leaf equivalence
   `p5LeafEquiv : TreeLeaf p5Tree_isTree 0 ≃ Fin 5`, surjective parity coloring
   `p5ParityColoring`, best match explanation `isExplainedByTwoBMG_p5ab` (hence `isTwoBMG_p5ab`),
   and sink-truncation explanations `isExplainedByTwoQBMG_p5Representative` for all six
   representatives `p5Representative i` (`i : Fin 6`).
2. **Four-leaf and three-leaf phylogenetic trees for `P₄` and `P₃` `2-qBMG`s**: the 4-vertex
   digraph `p4TreeWitnessDigraph` explained via the 6-vertex phylogenetic tree `p4Tree` with sink
   set `{v₁, v₄}` (`isExplainedByTwoQBMG_p4TreeWitnessDigraph`), and the 3-vertex digraph
   `p3TreeWitnessDigraph` explained via the 4-vertex phylogenetic star `p3Tree` with sink set
   `{v₁, v₃}` (`isExplainedByTwoQBMG_p3TreeWitnessDigraph`).

## Main declarations

- `Papers.arxiv_2408_09997.p5Tree`, `Papers.arxiv_2408_09997.p5Tree_isTree`,
  `Papers.arxiv_2408_09997.isPhylogeneticRootedTree_p5Tree`,
  `Papers.arxiv_2408_09997.p5LeafEquiv`, `Papers.arxiv_2408_09997.p5ParityColoring`,
  `Papers.arxiv_2408_09997.p5SinkSet`
- `Papers.arxiv_2408_09997.isExplainedByTwoBMG_p5ab`,
  `Papers.arxiv_2408_09997.isTwoBMG_p5ab`,
  `Papers.arxiv_2408_09997.isExplainedByTwoQBMG_p5Representative`
- `Papers.arxiv_2408_09997.p4TreeWitnessDigraph`, `Papers.arxiv_2408_09997.p4Tree`,
  `Papers.arxiv_2408_09997.p4Tree_isTree`,
  `Papers.arxiv_2408_09997.isPhylogeneticRootedTree_p4Tree`,
  `Papers.arxiv_2408_09997.p4LeafEquiv`, `Papers.arxiv_2408_09997.p4ParityColoring`,
  `Papers.arxiv_2408_09997.p4SinkSet`,
  `Papers.arxiv_2408_09997.isExplainedByTwoQBMG_p4TreeWitnessDigraph`,
  `Papers.arxiv_2408_09997.p4TreeWitnessDigraph_toSimpleGraphInclusive`,
  `Papers.arxiv_2408_09997.nonempty_iso_pathGraph_p4TreeWitnessDigraph`
- `Papers.arxiv_2408_09997.p3TreeWitnessDigraph`, `Papers.arxiv_2408_09997.p3Tree`,
  `Papers.arxiv_2408_09997.p3Tree_isTree`,
  `Papers.arxiv_2408_09997.isPhylogeneticRootedTree_p3Tree`,
  `Papers.arxiv_2408_09997.p3LeafEquiv`, `Papers.arxiv_2408_09997.p3ParityColoring`,
  `Papers.arxiv_2408_09997.p3SinkSet`,
  `Papers.arxiv_2408_09997.isExplainedByTwoQBMG_p3TreeWitnessDigraph`,
  `Papers.arxiv_2408_09997.p3TreeWitnessDigraph_toSimpleGraphInclusive`,
  `Papers.arxiv_2408_09997.nonempty_iso_pathGraph_p3TreeWitnessDigraph`

## Source correspondence

- `manuscript.tex` (`arXiv:2408.09997v1`):
  - Section 3, Remark accompanying Figure 2 (, lines 221–230): phylogenetic
    tree `(T, σ_p)` explaining `P₅^(ab)` as a `2-BMG` and the remaining five `P₅` `2-qBMG`s via
    sink-truncation maps.
  - Section 3, Remark  and Figure  (lines 266–278):
    phylogenetic trees and sink-truncation maps explaining `2-qBMG`s whose underlying undirected
    graphs are `P₄` and `P₃`.

## Formalization Notes

None in the phylogenetic tree remarks of Section 3 (note that `isTwoBMG_p5ab` simultaneously serves
as the phylogenetic `2-BMG` witness refuting Corollary `\ref{cor:un2BMG-cograph}`, formalized in
`Papers/arxiv_2408_09997/Errata.lean`).
-/

public section

namespace Papers.arxiv_2408_09997

open Finset Function SimpleGraph

private theorem toSimpleGraphInclusive_adj_iff_raw_tw {W : Type*} {D : Digraph W} {u v : W} :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) := by
  change (SimpleGraph.fromRel D.Adj).Adj u v ↔ _; exact SimpleGraph.fromRel_adj _ _ _

/-! ### 1. Phylogenetic Tree Explaining All Six `P₅` `2-qBMG`s -/

section P5TreeWitnesses

/-- The 8-vertex phylogenetic tree with root `0`, cherry parents `1` (of leaves `3, 4`) and `2`
(of leaves `6, 7`), and direct root-child leaf `5`. -/
def p5Tree : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 5), s(1, 3), s(1, 4), s(2, 6), s(2, 7)}

theorem p5Tree_def :
    p5Tree = SimpleGraph.fromEdgeSet
      {s(0, 1), s(0, 2), s(0, 5), s(1, 3), s(1, 4), s(2, 6), s(2, 7)} := by rfl

/-- Explicit edge characterization of `p5Tree`. -/
@[simp, grind =]
theorem p5Tree_adj (u v : Fin 8) :
    p5Tree.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 5) ∨
        s(u, v) = s(1, 3) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 6) ∨ s(u, v) = s(2, 7) := by
  rw [p5Tree_def, SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rintro rfl; revert u h; decide

/-- Decidability of adjacency for `p5Tree`. -/
instance instDecidableRelP5TreeAdj : DecidableRel p5Tree.Adj :=
  fun u v ↦ decidable_of_iff _ (p5Tree_adj u v).symm

private def p5RootWalk : (v : Fin 8) → p5Tree.Walk 0 v
  | 0 => .nil
  | 1 => .cons (by decide) .nil
  | 2 => .cons (by decide) .nil
  | 3 => .cons (by decide : p5Tree.Adj 0 1) (.cons (by decide) .nil)
  | 4 => .cons (by decide : p5Tree.Adj 0 1) (.cons (by decide) .nil)
  | 5 => .cons (by decide) .nil
  | 6 => .cons (by decide : p5Tree.Adj 0 2) (.cons (by decide) .nil)
  | 7 => .cons (by decide : p5Tree.Adj 0 2) (.cons (by decide) .nil)

private theorem p5RootWalk_isPath (v : Fin 8) : (p5RootWalk v).IsPath := by
  fin_cases v <;> simp [p5RootWalk, Walk.isPath_def]

/-- `p5Tree` is a tree on `Fin 8`. -/
theorem p5Tree_isTree : p5Tree.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ (p5RootWalk u).reachable.symm.trans (p5RootWalk v).reachable⟩, ?_⟩
  have hedge : p5Tree.edgeSet =
      (({s(0, 1), s(0, 2), s(0, 5), s(1, 3), s(1, 4), s(2, 6), s(2, 7)} :
        Finset (Sym2 (Fin 8))) : Set (Sym2 (Fin 8))) := by
    ext e; refine Sym2.ind (fun u v ↦ ?_) e
    simp
  rw [hedge, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

private theorem p5Tree_uniquePath_eq (v : Fin 8) :
    p5Tree_isTree.uniquePath 0 v = p5RootWalk v :=
  (p5Tree_isTree.uniquePath_eq_of_isPath (p5RootWalk_isPath v)).symm

private theorem p5Tree_isAncestor_iff (u v : Fin 8) :
    p5Tree_isTree.IsAncestor 0 u v ↔
      u = 0 ∨ u = v ∨ (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ (u = 2 ∧ (v = 6 ∨ v = 7)) := by
  rw [IsTree.isAncestor_def, p5Tree_uniquePath_eq]
  fin_cases v <;> (simp only [p5RootWalk, Walk.support_nil, Walk.support_cons, List.mem_cons,
    List.not_mem_nil]; revert u; decide)

private theorem p5Tree_isChild_iff (w v : Fin 8) :
    p5Tree_isTree.IsChild 0 w v ↔
      (w = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 5)) ∨
        (w = 1 ∧ (v = 3 ∨ v = 4)) ∨ (w = 2 ∧ (v = 6 ∨ v = 7)) := by
  rw [IsTree.isChild_def, p5Tree_adj, p5Tree_isAncestor_iff]
  revert w v; decide

private theorem p5Tree_children_eq_empty_iff (w : Fin 8) :
    p5Tree_isTree.children 0 w = ∅ ↔ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by
  simp only [Set.eq_empty_iff_forall_notMem, IsTree.mem_children_iff, p5Tree_isChild_iff]
  revert w; decide

/-- `(p5Tree, 0)` is a rooted phylogenetic tree: internal vertices `0, 1, 2` have at least two
children and vertices `3, 4, 5, 6, 7` are leaves. -/
theorem isPhylogeneticRootedTree_p5Tree : IsPhylogeneticRootedTree p5Tree_isTree 0 := by
  rw [isPhylogeneticRootedTree_iff]; intro w; fin_cases w
  · exact .inr ⟨1, (p5Tree_isChild_iff 0 1).mpr (by decide),
      2, (p5Tree_isChild_iff 0 2).mpr (by decide), by decide⟩
  · exact .inr ⟨3, (p5Tree_isChild_iff 1 3).mpr (by decide),
      4, (p5Tree_isChild_iff 1 4).mpr (by decide), by decide⟩
  · exact .inr ⟨6, (p5Tree_isChild_iff 2 6).mpr (by decide),
      7, (p5Tree_isChild_iff 2 7).mpr (by decide), by decide⟩
  all_goals exact .inl ((p5Tree_children_eq_empty_iff _).mpr (by decide))

/-- Canonical equivalence between the five leaves `{3, 4, 5, 6, 7}` of `(p5Tree, 0)` and `Fin 5`
(`3 ↦ 0, 4 ↦ 1, 5 ↦ 2, 6 ↦ 3, 7 ↦ 4`). -/
def p5LeafEquiv : TreeLeaf p5Tree_isTree 0 ≃ Fin 5 where
  toFun x :=
    if x.1 = 3 then 0 else if x.1 = 4 then 1 else if x.1 = 5 then 2 else if x.1 = 6 then 3 else 4
  invFun
    | 0 => ⟨3, (p5Tree_children_eq_empty_iff 3).mpr (by decide)⟩
    | 1 => ⟨4, (p5Tree_children_eq_empty_iff 4).mpr (by decide)⟩
    | 2 => ⟨5, (p5Tree_children_eq_empty_iff 5).mpr (by decide)⟩
    | 3 => ⟨6, (p5Tree_children_eq_empty_iff 6).mpr (by decide)⟩
    | 4 => ⟨7, (p5Tree_children_eq_empty_iff 7).mpr (by decide)⟩
  left_inv := fun ⟨w, hw⟩ ↦ by
    rcases (p5Tree_children_eq_empty_iff w).mp hw with rfl | rfl | rfl | rfl | rfl <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp, grind =] theorem p5LeafEquiv_apply (x : TreeLeaf p5Tree_isTree 0) :
    p5LeafEquiv x = if x.1 = 3 then 0 else if x.1 = 4 then 1 else if x.1 = 5 then 2 else
      if x.1 = 6 then 3 else 4 := by rfl

@[simp, grind =] theorem p5LeafEquiv_symm_val (i : Fin 5) :
    (p5LeafEquiv.symm i).1 = ⟨i.1 + 3, by omega⟩ := by fin_cases i <;> rfl

/-- Parity leaf two-coloring on `(p5Tree, 0)`: odd-indexed path vertices `{3, 5, 7}` (`v₁, v₃, v₅`)
map to `true`, and even-indexed path vertices `{4, 6}` (`v₂, v₄`) map to `false`. -/
def p5ParityColoring : TreeLeaf p5Tree_isTree 0 → Bool :=
  fun x ↦ decide (x.1 = 3 ∨ x.1 = 5 ∨ x.1 = 7)
theorem p5ParityColoring_def :
    p5ParityColoring = fun x ↦ decide (x.1 = 3 ∨ x.1 = 5 ∨ x.1 = 7) := by rfl
@[simp, grind =] theorem p5ParityColoring_apply (x : TreeLeaf p5Tree_isTree 0) :
    p5ParityColoring x = decide (x.1 = 3 ∨ x.1 = 5 ∨ x.1 = 7) := by rfl

/-- `p5ParityColoring` is surjective onto `Bool`. -/
theorem surjective_p5ParityColoring : Surjective p5ParityColoring :=
  Bool.forall_bool.mpr ⟨⟨p5LeafEquiv.symm 1, by simp⟩, ⟨p5LeafEquiv.symm 0, by simp⟩⟩

private def p5LcaFormula (u v : Fin 8) : Fin 8 :=
  if u = v then u
  else if (u = 1 ∨ u = 3 ∨ u = 4) ∧ (v = 1 ∨ v = 3 ∨ v = 4) then 1
  else if (u = 2 ∨ u = 6 ∨ u = 7) ∧ (v = 2 ∨ v = 6 ∨ v = 7) then 2
  else 0

private theorem p5Tree_lca_eq (u v : Fin 8) :
    lca p5Tree_isTree 0 u v = p5LcaFormula u v := by
  rw [lca_eq_iff]
  simp only [p5Tree_isAncestor_iff, p5LcaFormula]
  fin_cases u <;> (revert v; decide)

private theorem p5ab_adj_iff_bestMatchDigraph (i j : Fin 5) :
    p5ab.Adj i j ↔
      (bestMatchDigraph p5Tree_isTree 0 p5ParityColoring).Adj
        (p5LeafEquiv.symm i) (p5LeafEquiv.symm j) := by
  rw [bestMatchDigraph_adj, ← p5LeafEquiv.symm.forall_congr_right]
  simp only [p5ab_adj, p5ParityColoring_apply, p5LeafEquiv_symm_val, p5Tree_lca_eq,
    p5Tree_isAncestor_iff, p5LcaFormula]
  fin_cases i <;> (revert j; decide)

/-- Explicit digraph isomorphism between `p5ab` and `BMG(p5Tree, p5ParityColoring)`. -/
theorem nonempty_iso_p5ab_bestMatchDigraph :
    Nonempty (p5ab.Iso (bestMatchDigraph p5Tree_isTree 0 p5ParityColoring)) :=
  ⟨⟨p5LeafEquiv.symm, fun {i j} ↦ (p5ab_adj_iff_bestMatchDigraph i j).symm⟩⟩

/-- `p5ab` is explained as a 2-colored best match graph (`BMG`) by the rooted phylogenetic tree
`(p5Tree, 0)` and surjective parity coloring `p5ParityColoring`. -/
theorem isExplainedByTwoBMG_p5ab : IsExplainedByTwoBMG p5ab :=
  isExplainedByTwoBMG_iff.mpr ⟨8, p5Tree, p5Tree_isTree, 0, p5ParityColoring,
    isPhylogeneticRootedTree_p5Tree, surjective_p5ParityColoring,
    nonempty_iso_p5ab_bestMatchDigraph⟩

/-- `p5ab` is a two-colored best match graph (`2-BMG`). -/
theorem isTwoBMG_p5ab : IsTwoBMG p5ab :=
  isExplainedByTwoBMG_p5ab.isTwoBMG

/-- Sink sets on `TreeLeaf p5Tree_isTree 0` explaining each of the six `P₅` `2-qBMG`
representatives `p5Representative i` via `sinkTruncationMap`:
`{4, 7}`, `{4, 6}`, `{3, 7}`, `{7}`, `{6}`, and `∅`. -/
def p5SinkSet : Fin 6 → Set (TreeLeaf p5Tree_isTree 0)
  | 0 => {x | x.1 = 4 ∨ x.1 = 7}
  | 1 => {x | x.1 = 4 ∨ x.1 = 6}
  | 2 => {x | x.1 = 3 ∨ x.1 = 7}
  | 3 => {x | x.1 = 7}
  | 4 => {x | x.1 = 6}
  | 5 => ∅

theorem p5SinkSet_def : p5SinkSet = fun i : Fin 6 ↦ match i with
    | 0 => {x | x.1 = 4 ∨ x.1 = 7}
    | 1 => {x | x.1 = 4 ∨ x.1 = 6}
    | 2 => {x | x.1 = 3 ∨ x.1 = 7}
    | 3 => {x | x.1 = 7}
    | 4 => {x | x.1 = 6}
    | 5 => ∅ := by rfl

@[simp, grind =]
theorem mem_p5SinkSet (k : Fin 6) (x : TreeLeaf p5Tree_isTree 0) :
    x ∈ p5SinkSet k ↔
      (k = 0 ∧ (x.1 = 4 ∨ x.1 = 7)) ∨
        (k = 1 ∧ (x.1 = 4 ∨ x.1 = 6)) ∨
        (k = 2 ∧ (x.1 = 3 ∨ x.1 = 7)) ∨
        (k = 3 ∧ x.1 = 7) ∨
        (k = 4 ∧ x.1 = 6) := by
  fin_cases k <;> simp [p5SinkSet]

/-- On the empty sink set `p5SinkSet 5 = ∅` (`p5ab`), `sinkTruncationMap` recovers the best match
digraph `bestMatchDigraph p5Tree_isTree 0 p5ParityColoring` (just as `rootTruncationMap` does). -/
theorem quasiBestMatchDigraph_p5SinkSet_five :
    quasiBestMatchDigraph p5Tree_isTree 0 p5ParityColoring
      (sinkTruncationMap p5Tree_isTree 0 p5ParityColoring (p5SinkSet 5)) =
    bestMatchDigraph p5Tree_isTree 0 p5ParityColoring := by
  ext x y; rw [quasiBestMatchDigraph_sinkTruncationMap_adj]; simp

private theorem p5Representative_adj_iff_qBMG (k : Fin 6) (i j : Fin 5) :
    (quasiBestMatchDigraph p5Tree_isTree 0 p5ParityColoring
      (sinkTruncationMap p5Tree_isTree 0 p5ParityColoring (p5SinkSet k))).Adj
        (p5LeafEquiv.symm i) (p5LeafEquiv.symm j) ↔
      (p5Representative k).Adj i j := by
  rw [quasiBestMatchDigraph_sinkTruncationMap_adj, ← p5ab_adj_iff_bestMatchDigraph]
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [mem_p5SinkSet, p5Representative_adj, p5ab_adj, p5LeafEquiv_symm_val,
      Fin.isValue, Fin.reduceEq, true_and, false_and, false_or, or_false]
     revert i j; decide)

/-- Explicit isomorphism between each `p5Representative k` (`k : Fin 6`) and the quasi-best match
digraph on `(p5Tree, 0, p5ParityColoring)` with `sinkTruncationMap` for `p5SinkSet k`. -/
theorem nonempty_iso_p5Representative_quasiBestMatchDigraph (k : Fin 6) :
    Nonempty ((p5Representative k).Iso
      (quasiBestMatchDigraph p5Tree_isTree 0 p5ParityColoring
        (sinkTruncationMap p5Tree_isTree 0 p5ParityColoring (p5SinkSet k)))) :=
  ⟨⟨p5LeafEquiv.symm, fun {i j} ↦ p5Representative_adj_iff_qBMG k i j⟩⟩

/-- Every `P₅` `2-qBMG` representative `p5Representative k` (`k : Fin 6`) is explained by the
rooted phylogenetic tree `(p5Tree, 0)`, parity coloring `p5ParityColoring`, and a sink-truncation
map. -/
theorem isExplainedByTwoQBMG_p5Representative (k : Fin 6) :
    IsExplainedByTwoQBMG (p5Representative k) :=
  isExplainedByTwoQBMG_iff.mpr
    ⟨8, p5Tree, p5Tree_isTree, 0, p5ParityColoring,
      sinkTruncationMap p5Tree_isTree 0 p5ParityColoring (p5SinkSet k),
      isPhylogeneticRootedTree_p5Tree, surjective_p5ParityColoring,
      isTruncationMap_sinkTruncationMap p5Tree_isTree 0 p5ParityColoring (p5SinkSet k),
      nonempty_iso_p5Representative_quasiBestMatchDigraph k⟩

end P5TreeWitnesses

/-! ### 2. Phylogenetic Tree Explaining the `P₄` Witness Digraph -/

section P4TreeWitness

/-- The 4-vertex witness digraph with arc set `{1→0, 1→2, 2→3}` (`{v₂v₁, v₂v₃, v₃v₄}`). -/
def p4TreeWitnessDigraph : Digraph (Fin 4) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)

theorem p4TreeWitnessDigraph_def :
    p4TreeWitnessDigraph = ⟨fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)⟩ := by
  rfl

@[simp, grind =]
theorem p4TreeWitnessDigraph_adj (u v : Fin 4) :
    p4TreeWitnessDigraph.Adj u v ↔ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) := by rfl

/-- Decidability of adjacency for `p4TreeWitnessDigraph`. -/
instance instDecidableRelP4TreeWitnessDigraphAdj : DecidableRel p4TreeWitnessDigraph.Adj :=
  fun u v ↦ decidable_of_iff _ (p4TreeWitnessDigraph_adj u v).symm

/-- The inclusive underlying simple graph of `p4TreeWitnessDigraph` equals `pathGraph 4`. -/
theorem p4TreeWitnessDigraph_toSimpleGraphInclusive :
    p4TreeWitnessDigraph.toSimpleGraphInclusive = pathGraph 4 := by
  ext u v
  rw [toSimpleGraphInclusive_adj_iff_raw_tw, pathGraph_adj]
  revert u v; decide

/-- The inclusive underlying simple graph of `p4TreeWitnessDigraph` is isomorphic to
`pathGraph 4`. -/
theorem nonempty_iso_pathGraph_p4TreeWitnessDigraph :
    Nonempty (p4TreeWitnessDigraph.toSimpleGraphInclusive ≃g pathGraph 4) :=
  ⟨p4TreeWitnessDigraph_toSimpleGraphInclusive ▸ SimpleGraph.Iso.refl⟩

/-- The 6-vertex phylogenetic tree with root `0`, internal cherry parent `1` (of leaves `4, 5`),
and direct root-child leaves `2, 3`. -/
def p4Tree : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(1, 5)}

theorem p4Tree_def :
    p4Tree = SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(1, 5)} := by rfl

@[simp, grind =]
theorem p4Tree_adj (u v : Fin 6) :
    p4Tree.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨
        s(u, v) = s(1, 4) ∨ s(u, v) = s(1, 5) := by
  rw [p4Tree_def, SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rintro rfl; revert u h; decide

/-- Decidability of adjacency for `p4Tree`. -/
instance instDecidableRelP4TreeAdj : DecidableRel p4Tree.Adj :=
  fun u v ↦ decidable_of_iff _ (p4Tree_adj u v).symm

private def p4RootWalk : (v : Fin 6) → p4Tree.Walk 0 v
  | 0 => .nil
  | 1 => .cons (by decide) .nil
  | 2 => .cons (by decide) .nil
  | 3 => .cons (by decide) .nil
  | 4 => .cons (by decide : p4Tree.Adj 0 1) (.cons (by decide) .nil)
  | 5 => .cons (by decide : p4Tree.Adj 0 1) (.cons (by decide) .nil)

private theorem p4RootWalk_isPath (v : Fin 6) : (p4RootWalk v).IsPath := by
  fin_cases v <;> simp [p4RootWalk, Walk.isPath_def]

/-- `p4Tree` is a tree on `Fin 6`. -/
theorem p4Tree_isTree : p4Tree.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ (p4RootWalk u).reachable.symm.trans (p4RootWalk v).reachable⟩, ?_⟩
  have hedge : p4Tree.edgeSet =
      (({s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(1, 5)} :
        Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6))) := by
    ext e; refine Sym2.ind (fun u v ↦ ?_) e
    simp
  rw [hedge, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

private theorem p4Tree_uniquePath_eq (v : Fin 6) :
    p4Tree_isTree.uniquePath 0 v = p4RootWalk v :=
  (p4Tree_isTree.uniquePath_eq_of_isPath (p4RootWalk_isPath v)).symm

private theorem p4Tree_isAncestor_iff (u v : Fin 6) :
    p4Tree_isTree.IsAncestor 0 u v ↔ u = 0 ∨ u = v ∨ (u = 1 ∧ (v = 4 ∨ v = 5)) := by
  rw [IsTree.isAncestor_def, p4Tree_uniquePath_eq]
  fin_cases v <;> (simp only [p4RootWalk, Walk.support_nil, Walk.support_cons, List.mem_cons,
    List.not_mem_nil]; revert u; decide)

private theorem p4Tree_isChild_iff (w v : Fin 6) :
    p4Tree_isTree.IsChild 0 w v ↔
      (w = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (w = 1 ∧ (v = 4 ∨ v = 5)) := by
  rw [IsTree.isChild_def, p4Tree_adj, p4Tree_isAncestor_iff]
  revert w v; decide

private theorem p4Tree_children_eq_empty_iff (w : Fin 6) :
    p4Tree_isTree.children 0 w = ∅ ↔ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 := by
  simp only [Set.eq_empty_iff_forall_notMem, IsTree.mem_children_iff, p4Tree_isChild_iff]
  revert w; decide

/-- `(p4Tree, 0)` is a rooted phylogenetic tree. -/
theorem isPhylogeneticRootedTree_p4Tree : IsPhylogeneticRootedTree p4Tree_isTree 0 := by
  rw [isPhylogeneticRootedTree_iff]; intro w; fin_cases w
  · exact .inr ⟨1, (p4Tree_isChild_iff 0 1).mpr (by decide),
      2, (p4Tree_isChild_iff 0 2).mpr (by decide), by decide⟩
  · exact .inr ⟨4, (p4Tree_isChild_iff 1 4).mpr (by decide),
      5, (p4Tree_isChild_iff 1 5).mpr (by decide), by decide⟩
  all_goals exact .inl ((p4Tree_children_eq_empty_iff _).mpr (by decide))

/-- Canonical equivalence between the four leaves `{2, 3, 4, 5}` of `(p4Tree, 0)` and `Fin 4`
(`2 ↦ 0, 3 ↦ 1, 4 ↦ 2, 5 ↦ 3`). -/
def p4LeafEquiv : TreeLeaf p4Tree_isTree 0 ≃ Fin 4 where
  toFun x := if x.1 = 2 then 0 else if x.1 = 3 then 1 else if x.1 = 4 then 2 else 3
  invFun
    | 0 => ⟨2, (p4Tree_children_eq_empty_iff 2).mpr (by decide)⟩
    | 1 => ⟨3, (p4Tree_children_eq_empty_iff 3).mpr (by decide)⟩
    | 2 => ⟨4, (p4Tree_children_eq_empty_iff 4).mpr (by decide)⟩
    | 3 => ⟨5, (p4Tree_children_eq_empty_iff 5).mpr (by decide)⟩
  left_inv := fun ⟨w, hw⟩ ↦ by
    rcases (p4Tree_children_eq_empty_iff w).mp hw with rfl | rfl | rfl | rfl <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp, grind =] theorem p4LeafEquiv_apply (x : TreeLeaf p4Tree_isTree 0) :
    p4LeafEquiv x = if x.1 = 2 then 0 else if x.1 = 3 then 1 else if x.1 = 4 then 2 else 3 := by
  rfl

@[simp, grind =] theorem p4LeafEquiv_symm_val (i : Fin 4) :
    (p4LeafEquiv.symm i).1 = ⟨i.1 + 2, by omega⟩ := by fin_cases i <;> rfl

/-- Parity leaf two-coloring on `(p4Tree, 0)`: leaves `{2, 4}` (`v₁, v₃`) map to `true` and leaves
`{3, 5}` (`v₂, v₄`) map to `false`. -/
def p4ParityColoring : TreeLeaf p4Tree_isTree 0 → Bool :=
  fun x ↦ decide (x.1 = 2 ∨ x.1 = 4)
theorem p4ParityColoring_def :
    p4ParityColoring = fun x ↦ decide (x.1 = 2 ∨ x.1 = 4) := by rfl
@[simp, grind =] theorem p4ParityColoring_apply (x : TreeLeaf p4Tree_isTree 0) :
    p4ParityColoring x = decide (x.1 = 2 ∨ x.1 = 4) := by rfl

/-- `p4ParityColoring` is surjective onto `Bool`. -/
theorem surjective_p4ParityColoring : Surjective p4ParityColoring :=
  Bool.forall_bool.mpr ⟨⟨p4LeafEquiv.symm 1, by simp⟩, ⟨p4LeafEquiv.symm 0, by simp⟩⟩

/-- Sink leaf subset `{2, 5}` (`{v₁, v₄}`) on `(p4Tree, 0)`. -/
def p4SinkSet : Set (TreeLeaf p4Tree_isTree 0) := {x | x.1 = 2 ∨ x.1 = 5}
theorem p4SinkSet_def : p4SinkSet = {x : TreeLeaf p4Tree_isTree 0 | x.1 = 2 ∨ x.1 = 5} := by rfl
@[simp, grind =] theorem mem_p4SinkSet (x : TreeLeaf p4Tree_isTree 0) :
    x ∈ p4SinkSet ↔ x.1 = 2 ∨ x.1 = 5 := by rfl

private def p4LcaFormula (u v : Fin 6) : Fin 6 :=
  if u = v then u else if (u = 1 ∨ u = 4 ∨ u = 5) ∧ (v = 1 ∨ v = 4 ∨ v = 5) then 1 else 0

private theorem p4Tree_lca_eq (u v : Fin 6) :
    lca p4Tree_isTree 0 u v = p4LcaFormula u v := by
  rw [lca_eq_iff]; simp only [p4Tree_isAncestor_iff, p4LcaFormula]
  fin_cases u <;> (revert v; decide)

private theorem p4TreeWitnessDigraph_adj_iff_qBMG (i j : Fin 4) :
    (quasiBestMatchDigraph p4Tree_isTree 0 p4ParityColoring
      (sinkTruncationMap p4Tree_isTree 0 p4ParityColoring p4SinkSet)).Adj
        (p4LeafEquiv.symm i) (p4LeafEquiv.symm j) ↔
      p4TreeWitnessDigraph.Adj i j := by
  rw [quasiBestMatchDigraph_sinkTruncationMap_adj, bestMatchDigraph_adj,
    ← p4LeafEquiv.symm.forall_congr_right]
  simp only [p4TreeWitnessDigraph_adj, mem_p4SinkSet, p4ParityColoring_apply,
    p4LeafEquiv_symm_val, p4Tree_lca_eq, p4Tree_isAncestor_iff, p4LcaFormula]
  fin_cases i <;> (revert j; decide)

/-- Explicit digraph isomorphism between `p4TreeWitnessDigraph` and the quasi-best match digraph on
`(p4Tree, 0, p4ParityColoring)` with `sinkTruncationMap` for `p4SinkSet`. -/
theorem nonempty_iso_p4TreeWitnessDigraph_quasiBestMatchDigraph :
    Nonempty (p4TreeWitnessDigraph.Iso
      (quasiBestMatchDigraph p4Tree_isTree 0 p4ParityColoring
        (sinkTruncationMap p4Tree_isTree 0 p4ParityColoring p4SinkSet))) :=
  ⟨⟨p4LeafEquiv.symm, fun {i j} ↦ p4TreeWitnessDigraph_adj_iff_qBMG i j⟩⟩

/-- `p4TreeWitnessDigraph` is explained as a `2-qBMG` by `(p4Tree, 0)`, `p4ParityColoring`, and the
sink-truncation map for `p4SinkSet`. -/
theorem isExplainedByTwoQBMG_p4TreeWitnessDigraph :
    IsExplainedByTwoQBMG p4TreeWitnessDigraph :=
  isExplainedByTwoQBMG_iff.mpr
    ⟨6, p4Tree, p4Tree_isTree, 0, p4ParityColoring,
      sinkTruncationMap p4Tree_isTree 0 p4ParityColoring p4SinkSet,
      isPhylogeneticRootedTree_p4Tree, surjective_p4ParityColoring,
      isTruncationMap_sinkTruncationMap p4Tree_isTree 0 p4ParityColoring p4SinkSet,
      nonempty_iso_p4TreeWitnessDigraph_quasiBestMatchDigraph⟩

/-- `p4TreeWitnessDigraph` is a `2-qBMG`. -/
theorem isTwoQBMG_p4TreeWitnessDigraph : IsTwoQBMG p4TreeWitnessDigraph :=
  isExplainedByTwoQBMG_p4TreeWitnessDigraph.isTwoQBMG

end P4TreeWitness

/-! ### 3. Phylogenetic Tree Explaining the `P₃` Witness Digraph -/

section P3TreeWitness

/-- The 3-vertex witness digraph with arc set `{1→0, 1→2}` (`{v₂v₁, v₂v₃}`). -/
def p3TreeWitnessDigraph : Digraph (Fin 3) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)
theorem p3TreeWitnessDigraph_def :
    p3TreeWitnessDigraph = ⟨fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)⟩ := by rfl
@[simp, grind =] theorem p3TreeWitnessDigraph_adj (u v : Fin 3) :
    p3TreeWitnessDigraph.Adj u v ↔ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) := by rfl
/-- Decidability of adjacency for `p3TreeWitnessDigraph`. -/
instance instDecidableRelP3TreeWitnessDigraphAdj : DecidableRel p3TreeWitnessDigraph.Adj :=
  fun u v ↦ decidable_of_iff _ (p3TreeWitnessDigraph_adj u v).symm

/-- The inclusive underlying simple graph of `p3TreeWitnessDigraph` equals `pathGraph 3`. -/
theorem p3TreeWitnessDigraph_toSimpleGraphInclusive :
    p3TreeWitnessDigraph.toSimpleGraphInclusive = pathGraph 3 := by
  ext u v; rw [toSimpleGraphInclusive_adj_iff_raw_tw, pathGraph_adj]; revert u v; decide

/-- The inclusive underlying simple graph of `p3TreeWitnessDigraph` is isomorphic to
`pathGraph 3`. -/
theorem nonempty_iso_pathGraph_p3TreeWitnessDigraph :
    Nonempty (p3TreeWitnessDigraph.toSimpleGraphInclusive ≃g pathGraph 3) :=
  ⟨p3TreeWitnessDigraph_toSimpleGraphInclusive ▸ SimpleGraph.Iso.refl⟩

/-- The 4-vertex phylogenetic star tree with root `0` and leaves `1, 2, 3`. -/
def p3Tree : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3)}
theorem p3Tree_def : p3Tree = SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3)} := by rfl
@[simp, grind =] theorem p3Tree_adj (u v : Fin 4) :
    p3Tree.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) := by
  rw [p3Tree_def, SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩; rintro rfl; revert u h; decide
/-- Decidability of adjacency for `p3Tree`. -/
instance instDecidableRelP3TreeAdj : DecidableRel p3Tree.Adj :=
  fun u v ↦ decidable_of_iff _ (p3Tree_adj u v).symm

private def p3RootWalk : (v : Fin 4) → p3Tree.Walk 0 v
  | 0 => .nil | 1 => .cons (by decide) .nil | 2 => .cons (by decide) .nil
  | 3 => .cons (by decide) .nil

private theorem p3RootWalk_isPath (v : Fin 4) : (p3RootWalk v).IsPath := by
  fin_cases v <;> simp [p3RootWalk, Walk.isPath_def]

/-- `p3Tree` is a tree on `Fin 4`. -/
theorem p3Tree_isTree : p3Tree.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ (p3RootWalk u).reachable.symm.trans (p3RootWalk v).reachable⟩, ?_⟩
  have hedge : p3Tree.edgeSet =
      (({s(0, 1), s(0, 2), s(0, 3)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) := by
    ext e; refine Sym2.ind (fun u v ↦ ?_) e; simp
  rw [hedge, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

private theorem p3Tree_uniquePath_eq (v : Fin 4) :
    p3Tree_isTree.uniquePath 0 v = p3RootWalk v :=
  (p3Tree_isTree.uniquePath_eq_of_isPath (p3RootWalk_isPath v)).symm

private theorem p3Tree_isAncestor_iff (u v : Fin 4) :
    p3Tree_isTree.IsAncestor 0 u v ↔ u = 0 ∨ u = v := by
  rw [IsTree.isAncestor_def, p3Tree_uniquePath_eq]; fin_cases v <;> simp [p3RootWalk]

private theorem p3Tree_isChild_iff (w v : Fin 4) :
    p3Tree_isTree.IsChild 0 w v ↔ w = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3) := by
  rw [IsTree.isChild_def, p3Tree_adj, p3Tree_isAncestor_iff]; revert w v; decide

private theorem p3Tree_children_eq_empty_iff (w : Fin 4) :
    p3Tree_isTree.children 0 w = ∅ ↔ w = 1 ∨ w = 2 ∨ w = 3 := by
  simp only [Set.eq_empty_iff_forall_notMem, IsTree.mem_children_iff, p3Tree_isChild_iff]
  revert w; decide

/-- `(p3Tree, 0)` is a rooted phylogenetic tree. -/
theorem isPhylogeneticRootedTree_p3Tree : IsPhylogeneticRootedTree p3Tree_isTree 0 := by
  rw [isPhylogeneticRootedTree_iff]; intro w; fin_cases w
  · exact .inr ⟨1, (p3Tree_isChild_iff 0 1).mpr (by decide),
      2, (p3Tree_isChild_iff 0 2).mpr (by decide), by decide⟩
  all_goals exact .inl ((p3Tree_children_eq_empty_iff _).mpr (by decide))

/-- Canonical equivalence between the three leaves `{1, 2, 3}` of `(p3Tree, 0)` and `Fin 3`
(`1 ↦ 0, 2 ↦ 1, 3 ↦ 2`). -/
def p3LeafEquiv : TreeLeaf p3Tree_isTree 0 ≃ Fin 3 where
  toFun x := if x.1 = 1 then 0 else if x.1 = 2 then 1 else 2
  invFun
    | 0 => ⟨1, (p3Tree_children_eq_empty_iff 1).mpr (by decide)⟩
    | 1 => ⟨2, (p3Tree_children_eq_empty_iff 2).mpr (by decide)⟩
    | 2 => ⟨3, (p3Tree_children_eq_empty_iff 3).mpr (by decide)⟩
  left_inv := fun ⟨w, hw⟩ ↦ by
    rcases (p3Tree_children_eq_empty_iff w).mp hw with rfl | rfl | rfl <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp, grind =] theorem p3LeafEquiv_apply (x : TreeLeaf p3Tree_isTree 0) :
    p3LeafEquiv x = if x.1 = 1 then 0 else if x.1 = 2 then 1 else 2 := by rfl

@[simp, grind =] theorem p3LeafEquiv_symm_val (i : Fin 3) :
    (p3LeafEquiv.symm i).1 = ⟨i.1 + 1, by omega⟩ := by fin_cases i <;> rfl

/-- Parity leaf two-coloring on `(p3Tree, 0)`: leaves `{1, 3}` (`v₁, v₃`) map to `true` and leaf
`2` (`v₂`) maps to `false`. -/
def p3ParityColoring : TreeLeaf p3Tree_isTree 0 → Bool :=
  fun x ↦ decide (x.1 = 1 ∨ x.1 = 3)
theorem p3ParityColoring_def :
    p3ParityColoring = fun x ↦ decide (x.1 = 1 ∨ x.1 = 3) := by rfl
@[simp, grind =] theorem p3ParityColoring_apply (x : TreeLeaf p3Tree_isTree 0) :
    p3ParityColoring x = decide (x.1 = 1 ∨ x.1 = 3) := by rfl

/-- `p3ParityColoring` is surjective onto `Bool`. -/
theorem surjective_p3ParityColoring : Surjective p3ParityColoring :=
  Bool.forall_bool.mpr ⟨⟨p3LeafEquiv.symm 1, by simp⟩, ⟨p3LeafEquiv.symm 0, by simp⟩⟩

/-- Sink leaf subset `{1, 3}` (`{v₁, v₃}`) on `(p3Tree, 0)`. -/
def p3SinkSet : Set (TreeLeaf p3Tree_isTree 0) := {x | x.1 = 1 ∨ x.1 = 3}
theorem p3SinkSet_def : p3SinkSet = {x : TreeLeaf p3Tree_isTree 0 | x.1 = 1 ∨ x.1 = 3} := by rfl
@[simp, grind =] theorem mem_p3SinkSet (x : TreeLeaf p3Tree_isTree 0) :
    x ∈ p3SinkSet ↔ x.1 = 1 ∨ x.1 = 3 := by rfl

private theorem p3Tree_lca_eq (u v : Fin 4) :
    lca p3Tree_isTree 0 u v = if u = v then u else 0 := by
  rw [lca_eq_iff]
  simp only [p3Tree_isAncestor_iff]
  revert u v; decide

private theorem p3TreeWitnessDigraph_adj_iff_qBMG (i j : Fin 3) :
    (quasiBestMatchDigraph p3Tree_isTree 0 p3ParityColoring
      (sinkTruncationMap p3Tree_isTree 0 p3ParityColoring p3SinkSet)).Adj
        (p3LeafEquiv.symm i) (p3LeafEquiv.symm j) ↔
      p3TreeWitnessDigraph.Adj i j := by
  rw [quasiBestMatchDigraph_sinkTruncationMap_adj, bestMatchDigraph_adj,
    ← p3LeafEquiv.symm.forall_congr_right]
  simp only [p3TreeWitnessDigraph_adj, mem_p3SinkSet, p3ParityColoring_apply,
    p3LeafEquiv_symm_val, p3Tree_lca_eq, p3Tree_isAncestor_iff]
  fin_cases i <;> (revert j; decide)

/-- Explicit digraph isomorphism between `p3TreeWitnessDigraph` and the quasi-best match digraph on
`(p3Tree, 0, p3ParityColoring)` with `sinkTruncationMap` for `p3SinkSet`. -/
theorem nonempty_iso_p3TreeWitnessDigraph_quasiBestMatchDigraph :
    Nonempty (p3TreeWitnessDigraph.Iso
      (quasiBestMatchDigraph p3Tree_isTree 0 p3ParityColoring
        (sinkTruncationMap p3Tree_isTree 0 p3ParityColoring p3SinkSet))) :=
  ⟨⟨p3LeafEquiv.symm, fun {i j} ↦ p3TreeWitnessDigraph_adj_iff_qBMG i j⟩⟩

/-- `p3TreeWitnessDigraph` is explained as a `2-qBMG` by `(p3Tree, 0)`, `p3ParityColoring`, and the
sink-truncation map for `p3SinkSet`. -/
theorem isExplainedByTwoQBMG_p3TreeWitnessDigraph :
    IsExplainedByTwoQBMG p3TreeWitnessDigraph :=
  isExplainedByTwoQBMG_iff.mpr
    ⟨4, p3Tree, p3Tree_isTree, 0, p3ParityColoring,
      sinkTruncationMap p3Tree_isTree 0 p3ParityColoring p3SinkSet,
      isPhylogeneticRootedTree_p3Tree, surjective_p3ParityColoring,
      isTruncationMap_sinkTruncationMap p3Tree_isTree 0 p3ParityColoring p3SinkSet,
      nonempty_iso_p3TreeWitnessDigraph_quasiBestMatchDigraph⟩

/-- `p3TreeWitnessDigraph` is a `2-qBMG`. -/
theorem isTwoQBMG_p3TreeWitnessDigraph : IsTwoQBMG p3TreeWitnessDigraph :=
  isExplainedByTwoQBMG_p3TreeWitnessDigraph.isTwoQBMG

end P3TreeWitness

end Papers.arxiv_2408_09997
