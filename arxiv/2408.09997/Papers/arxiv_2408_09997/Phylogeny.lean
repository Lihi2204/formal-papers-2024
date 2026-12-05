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

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2408_09997.Defs

import Mathlib.Tactic.FinCases

/-!
# Rooted Phylogenetic Trees, Lowest Common Ancestors, `BMG`, and `qBMG`

Rooted phylogenetic trees, lowest common ancestors (`lca`), best match digraphs (`BMG`),
truncation maps (`u_T`), sink-truncation maps, and quasi-best match digraphs (`qBMG`) from
Section 2 of Annachiara Korchmaros, *Forbidden paths and cycles in the undirected underlying graph
of a 2-quasi best match graph* (`arXiv:2408.09997v1`), proved under standard Lean axioms:

1. **Rooted phylogenetic trees and lowest common ancestors**: `IsPhylogeneticRootedTree`,
   `IsRootedLeaf`, `TreeLeaf`, `exists_isTree_pathGraph_three_phylogenetic_and_not`,
   `existsUnique_lca`, `lca`, and its order-theoretic/ultrametric laws.
2. **Best match digraphs, truncation maps, and quasi-best match digraphs**: `bestMatchDigraph`,
   `IsTruncationMap`, `rootTruncationMap`, `sinkTruncationMap`, and `quasiBestMatchDigraph`.
3. **Tree-explained `2-BMG` and `2-qBMG` soundness**: `isTwoQBMG_quasiBestMatchDigraph`,
   `isTwoQBMG_bestMatchDigraph`, `isTwoBMG_bestMatchDigraph`, `IsExplainedByTwoBMG`, and
   `IsExplainedByTwoQBMG`.

## Main declarations

- `Papers.arxiv_2408_09997.IsPhylogeneticRootedTree`,
  `Papers.arxiv_2408_09997.IsRootedLeaf`, `Papers.arxiv_2408_09997.TreeLeaf`,
  `Papers.arxiv_2408_09997.existsUnique_lca`, `Papers.arxiv_2408_09997.lca`,
  `Papers.arxiv_2408_09997.lca_eq_iff`
- `Papers.arxiv_2408_09997.bestMatchDigraph`, `Papers.arxiv_2408_09997.IsTruncationMap`,
  `Papers.arxiv_2408_09997.rootTruncationMap`, `Papers.arxiv_2408_09997.sinkTruncationMap`,
  `Papers.arxiv_2408_09997.quasiBestMatchDigraph`,
  `Papers.arxiv_2408_09997.quasiBestMatchDigraph_sinkTruncationMap_adj`
- `Papers.arxiv_2408_09997.isTwoQBMG_quasiBestMatchDigraph`,
  `Papers.arxiv_2408_09997.isTwoQBMG_bestMatchDigraph`,
  `Papers.arxiv_2408_09997.isTwoBMG_bestMatchDigraph`,
  `Papers.arxiv_2408_09997.IsExplainedByTwoBMG`,
  `Papers.arxiv_2408_09997.IsExplainedByTwoQBMG`

## Source correspondence

- `manuscript.tex` (`arXiv:2408.09997v1`):
  - Section 1 (line 90): quasi-best match graphs as directed vertex-colored graphs explained by
    phylogenetic trees.
  - Section 2 (, lines 154–159): rooted phylogenetic trees, leaf-colored trees
    `(T, σ)` with surjective `σ : L → S`, lowest common ancestor `lca(x, y)`, best matches and
    `BMG(T, σ)`, truncation maps `u_T : L × S → T`, quasi-best matches, `qBMG(T, σ, u_T)`, and
    `|S|-qBMG`s.

## Formalization Notes

None in Section 2's phylogenetic tree, `BMG`, and `qBMG` definitions.
-/

public section

namespace Papers.arxiv_2408_09997

open Finset Function SimpleGraph

private lemma bool_eq_of_ne_of_ne_phylo {a b c : Bool} (h₁ : a ≠ b) (h₂ : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-! ### 1. Rooted Phylogenetic Trees and Lowest Common Ancestors -/

section PhylogeneticAndLCA

variable {W : Type*} {T : SimpleGraph W}

/-- A rooted tree `(T, ρ)` is phylogenetic if every vertex is either a leaf (`children ρ w = ∅`)
or has at least two children (`¬ (children ρ w).Subsingleton`). -/
def IsPhylogeneticRootedTree (hT : T.IsTree) (ρ : W) : Prop :=
  ∀ w : W, (hT.children ρ w).Subsingleton → hT.children ρ w = ∅

theorem isPhylogeneticRootedTree_def (hT : T.IsTree) (ρ : W) :
    IsPhylogeneticRootedTree hT ρ =
      ∀ w : W, (hT.children ρ w).Subsingleton → hT.children ρ w = ∅ := by rfl

/-- A rooted tree `(T, ρ)` is phylogenetic iff every vertex is either a leaf or has at least two
distinct children. -/
@[simp, grind =]
theorem isPhylogeneticRootedTree_iff (hT : T.IsTree) {ρ : W} :
    IsPhylogeneticRootedTree hT ρ ↔
      ∀ w : W, hT.children ρ w = ∅ ∨ (hT.children ρ w).Nontrivial := by
  rw [isPhylogeneticRootedTree_def]; refine forall_congr' fun w ↦ ?_
  rw [← Set.not_subsingleton_iff]
  exact ⟨fun h ↦ by by_cases hs : (hT.children ρ w).Subsingleton; exacts [.inl (h hs), .inr hs],
    fun h hs ↦ h.elim id fun hns ↦ (hns hs).elim⟩

/-- A vertex `w` is a rooted leaf of `(T, ρ)` if no vertex is a child of `w` relative to `ρ`. -/
def IsRootedLeaf (hT : T.IsTree) (ρ w : W) : Prop := ∀ v : W, ¬ hT.IsChild ρ w v

theorem isRootedLeaf_def (hT : T.IsTree) (ρ w : W) :
    IsRootedLeaf hT ρ w = ∀ v : W, ¬ hT.IsChild ρ w v := by rfl

/-- Equivalence between having no children (`IsRootedLeaf`) and `hT.children ρ w = ∅`. -/
@[simp, grind =]
theorem isRootedLeaf_iff_children_eq_empty (hT : T.IsTree) {ρ w : W} :
    IsRootedLeaf hT ρ w ↔ hT.children ρ w = ∅ := by
  rw [isRootedLeaf_def, Set.eq_empty_iff_forall_notMem]; rfl

/-- The subtype of leaves `{w : W // hT.children ρ w = ∅}` of a rooted tree `(T, ρ)`. -/
abbrev TreeLeaf (hT : T.IsTree) (ρ : W) : Type _ := {w : W // hT.children ρ w = ∅}

/-- Positive and negative benchmark on `pathGraph 3`: rooting at the central vertex `1` yields a
2-leaf phylogenetic cherry tree (`children 1 1 = {0, 2}`), whereas rooting at endpoint `0` is not
phylogenetic (`children 0 0 = {1}`). -/
theorem exists_isTree_pathGraph_three_phylogenetic_and_not :
    ∃ hT : (pathGraph 3).IsTree,
      IsPhylogeneticRootedTree hT 1 ∧ ¬ IsPhylogeneticRootedTree hT 0 := by
  have hT : (pathGraph 3).IsTree :=
    ⟨connected_pathGraph_add_one 2, isAcyclic_hasse_of_linearOrder (Fin 3)⟩
  refine ⟨hT, (isPhylogeneticRootedTree_iff hT).mpr fun w ↦ ?_, fun hphylo ↦ ?_⟩
  · fin_cases w
    · refine .inl (Set.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_)
      have hne : c ≠ (1 : Fin 3) := hc.ne_root
      have hadj := hc.adj; rw [pathGraph_adj] at hadj; fin_cases c <;> simp_all
    · exact .inr ⟨0, ⟨by simp [pathGraph_adj], hT.isAncestor_root 1 0⟩,
        2, ⟨by simp [pathGraph_adj], hT.isAncestor_root 1 2⟩, by decide⟩
    · refine .inl (Set.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_)
      have hne : c ≠ (1 : Fin 3) := hc.ne_root
      have hadj := hc.adj; rw [pathGraph_adj] at hadj; fin_cases c <;> simp_all
  · rw [isPhylogeneticRootedTree_def] at hphylo
    have h1 : hT.IsChild 0 0 1 := ⟨by simp [pathGraph_adj], hT.isAncestor_root 0 1⟩
    have hsub : (hT.children 0 0).Subsingleton := fun x hx y hy ↦ by
      have hx' := hx.adj; have hy' := hy.adj
      rw [pathGraph_adj] at hx' hy'; fin_cases x <;> fin_cases y <;> simp_all
    exact Set.eq_empty_iff_forall_notMem.mp (hphylo 0 hsub) 1 h1

/-- Any two ancestors of a common vertex `x` in `(T, ρ)` are comparable under `hT.IsAncestor ρ`. -/
theorem isAncestor_total_of_isAncestor (hT : T.IsTree) {ρ a b x : W}
    (ha : hT.IsAncestor ρ a x) (hb : hT.IsAncestor ρ b x) :
    hT.IsAncestor ρ a b ∨ hT.IsAncestor ρ b a := by
  have happ : (hT.uniquePath ρ b).append (hT.uniquePath b x) = hT.uniquePath ρ x :=
    hT.uniquePath_append_of_mem_support hb
  rw [hT.isAncestor_def, ← happ, Walk.mem_support_append_iff] at ha
  rcases ha with hab | hbx
  · exact .inl hab
  · refine .inr (hT.isAncestor_iff_dist_add_dist_eq.mpr ?_)
    have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hbx
    have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp (happ ▸
      (Walk.mem_support_append_iff _ _).mpr (.inr hbx))
    have h3 := hT.isAncestor_iff_dist_add_dist_eq.mp hb
    omega

/-- Existence and uniqueness of the lowest common ancestor of `u` and `v` in an arbitrary rooted
tree `(T, ρ)`. -/
theorem existsUnique_lca (hT : T.IsTree) (ρ u v : W) :
    ∃! c : W, (hT.IsAncestor ρ c u ∧ hT.IsAncestor ρ c v) ∧
      ∀ a : W, hT.IsAncestor ρ a u → hT.IsAncestor ρ a v → hT.IsAncestor ρ a c := by
  classical
  let S : Finset W := hT.ancestorFinset ρ u ∩ hT.ancestorFinset ρ v
  have hS : S.Nonempty :=
    ⟨ρ, mem_inter.mpr ⟨(hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root ρ u),
      (hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root ρ v)⟩⟩
  obtain ⟨c, hcS, hcmax⟩ := S.exists_max_image (T.vertexLength ρ) hS
  obtain ⟨hcu, hcv⟩ : hT.IsAncestor ρ c u ∧ hT.IsAncestor ρ c v := by simpa [S] using hcS
  have hc_greatest : ∀ a : W, hT.IsAncestor ρ a u → hT.IsAncestor ρ a v → hT.IsAncestor ρ a c := by
    intro a hau hav
    have hle : T.vertexLength ρ a ≤ T.vertexLength ρ c := hcmax a (by simp [S, hau, hav])
    rcases isAncestor_total_of_isAncestor hT hau hcu with hac | hca
    · exact hac
    · by_cases hca_eq : c = a
      · exact hca_eq ▸ hT.isAncestor_refl ρ c
      · exact (Nat.not_lt.mpr hle (hT.vertexLength_lt_of_isAncestor_ne hca hca_eq)).elim
  exact ⟨c, ⟨⟨hcu, hcv⟩, hc_greatest⟩, fun c' ⟨⟨hc'u, hc'v⟩, hc'_greatest⟩ ↦
    hT.isAncestor_antisymm (hc_greatest c' hc'u hc'v) (hc'_greatest c hcu hcv)⟩

/-- The lowest common ancestor `lca hT ρ u v` of `u` and `v` in a rooted tree `(T, ρ)`. -/
noncomputable def lca (hT : T.IsTree) (ρ u v : W) : W :=
  Classical.choose (existsUnique_lca hT ρ u v)

/-- `lca hT ρ u v` is an ancestor of `u`. -/
@[simp]
theorem isAncestor_lca_left (hT : T.IsTree) (ρ u v : W) :
    hT.IsAncestor ρ (lca hT ρ u v) u :=
  (Classical.choose_spec (existsUnique_lca hT ρ u v)).1.1.1

/-- `lca hT ρ u v` is an ancestor of `v`. -/
@[simp]
theorem isAncestor_lca_right (hT : T.IsTree) (ρ u v : W) :
    hT.IsAncestor ρ (lca hT ρ u v) v :=
  (Classical.choose_spec (existsUnique_lca hT ρ u v)).1.1.2

/-- Universal property of `lca hT ρ u v`: `a` is an ancestor of `lca hT ρ u v` iff `a` is an
ancestor of both `u` and `v`. -/
@[simp, grind =]
theorem isAncestor_lca_iff (hT : T.IsTree) {ρ a u v : W} :
    hT.IsAncestor ρ a (lca hT ρ u v) ↔ hT.IsAncestor ρ a u ∧ hT.IsAncestor ρ a v :=
  ⟨fun h ↦ ⟨hT.isAncestor_trans h (isAncestor_lca_left hT ρ u v),
      hT.isAncestor_trans h (isAncestor_lca_right hT ρ u v)⟩,
    fun ⟨hau, hav⟩ ↦ (Classical.choose_spec (existsUnique_lca hT ρ u v)).1.2 a hau hav⟩

/-- Uniqueness characterization `lca hT ρ u v = c` in terms of common ancestors. -/
theorem lca_eq_iff (hT : T.IsTree) {ρ u v c : W} :
    lca hT ρ u v = c ↔
      (hT.IsAncestor ρ c u ∧ hT.IsAncestor ρ c v) ∧
        ∀ a : W, hT.IsAncestor ρ a u → hT.IsAncestor ρ a v → hT.IsAncestor ρ a c :=
  ⟨fun h ↦ h ▸ ⟨⟨isAncestor_lca_left hT ρ u v, isAncestor_lca_right hT ρ u v⟩,
      fun _ hau hav ↦ (isAncestor_lca_iff hT).mpr ⟨hau, hav⟩⟩,
    fun ⟨⟨hcu, hcv⟩, hmax⟩ ↦ hT.isAncestor_antisymm
      (hmax _ (isAncestor_lca_left hT ρ u v) (isAncestor_lca_right hT ρ u v))
      ((isAncestor_lca_iff hT).mpr ⟨hcu, hcv⟩)⟩

/-- Symmetry of the lowest common ancestor. -/
theorem lca_comm (hT : T.IsTree) (ρ u v : W) : lca hT ρ u v = lca hT ρ v u :=
  hT.isAncestor_antisymm
    ((isAncestor_lca_iff hT).mpr ⟨isAncestor_lca_right hT ρ u v, isAncestor_lca_left hT ρ u v⟩)
    ((isAncestor_lca_iff hT).mpr ⟨isAncestor_lca_right hT ρ v u, isAncestor_lca_left hT ρ v u⟩)

/-- Idempotence of the lowest common ancestor. -/
@[simp]
theorem lca_self (hT : T.IsTree) (ρ u : W) : lca hT ρ u u = u :=
  hT.isAncestor_antisymm (isAncestor_lca_left hT ρ u u)
    ((isAncestor_lca_iff hT).mpr ⟨hT.isAncestor_refl ρ u, hT.isAncestor_refl ρ u⟩)

/-- The lowest common ancestor of the root `ρ` with any vertex `v` is `ρ`. -/
@[simp]
theorem lca_root_left (hT : T.IsTree) (ρ v : W) : lca hT ρ ρ v = ρ :=
  (hT.isAncestor_root_iff).mp (isAncestor_lca_left hT ρ ρ v)

/-- The lowest common ancestor of any vertex `u` with the root `ρ` is `ρ`. -/
@[simp]
theorem lca_root_right (hT : T.IsTree) (ρ u : W) : lca hT ρ u ρ = ρ :=
  (hT.isAncestor_root_iff).mp (isAncestor_lca_right hT ρ u ρ)

/-- `lca hT ρ u v = u` if and only if `u` is an ancestor of `v`. -/
theorem lca_eq_left_iff (hT : T.IsTree) {ρ u v : W} :
    lca hT ρ u v = u ↔ hT.IsAncestor ρ u v :=
  ⟨fun h ↦ h ▸ isAncestor_lca_right hT ρ u v,
    fun huv ↦ hT.isAncestor_antisymm (isAncestor_lca_left hT ρ u v)
      ((isAncestor_lca_iff hT).mpr ⟨hT.isAncestor_refl ρ u, huv⟩)⟩

/-- `lca hT ρ u v = v` if and only if `v` is an ancestor of `u`. -/
theorem lca_eq_right_iff (hT : T.IsTree) {ρ u v : W} :
    lca hT ρ u v = v ↔ hT.IsAncestor ρ v u := by
  rw [lca_comm hT, lca_eq_left_iff hT]

/-- Ultrametric comparability of lowest common ancestors along a shared vertex `x`. -/
theorem isAncestor_lca_or_isAncestor_lca (hT : T.IsTree) (ρ x y z : W) :
    hT.IsAncestor ρ (lca hT ρ x y) (lca hT ρ x z) ∨
      hT.IsAncestor ρ (lca hT ρ x z) (lca hT ρ x y) :=
  isAncestor_total_of_isAncestor hT (isAncestor_lca_left hT ρ x y) (isAncestor_lca_left hT ρ x z)

/-- Strict ultrametric tie-breaking: if `lca hT ρ x z` is a strict ancestor of `lca hT ρ x y`,
then `lca hT ρ y z = lca hT ρ x z`. -/
theorem lca_eq_of_strict_isAncestor_lca (hT : T.IsTree) {ρ x y z : W}
    (hanc : hT.IsAncestor ρ (lca hT ρ x z) (lca hT ρ x y))
    (hne : lca hT ρ x z ≠ lca hT ρ x y) :
    lca hT ρ y z = lca hT ρ x z := by
  have h1 : hT.IsAncestor ρ (lca hT ρ x z) (lca hT ρ y z) :=
    (isAncestor_lca_iff hT).mpr
      ⟨hT.isAncestor_trans hanc (isAncestor_lca_right hT ρ x y), isAncestor_lca_right hT ρ x z⟩
  rcases isAncestor_total_of_isAncestor hT
      (isAncestor_lca_right hT ρ x y) (isAncestor_lca_left hT ρ y z) with hxy_yz | hyz_xy
  · have hcontra : hT.IsAncestor ρ (lca hT ρ x y) (lca hT ρ x z) :=
      (isAncestor_lca_iff hT).mpr
        ⟨isAncestor_lca_left hT ρ x y,
          hT.isAncestor_trans hxy_yz (isAncestor_lca_right hT ρ y z)⟩
    exact (hne (hT.isAncestor_antisymm hanc hcontra)).elim
  · have h2 : hT.IsAncestor ρ (lca hT ρ y z) (lca hT ρ x z) :=
      (isAncestor_lca_iff hT).mpr
        ⟨hT.isAncestor_trans hyz_xy (isAncestor_lca_left hT ρ x y),
          isAncestor_lca_right hT ρ y z⟩
    exact hT.isAncestor_antisymm h2 h1

end PhylogeneticAndLCA

/-! ### 2. Best Match Digraphs, Truncation Maps, and Quasi-Best Match Digraphs -/

section BestMatchAndQuasiBestMatch

variable {V W S : Type*} {T : SimpleGraph W}

/-- The best match digraph `BMG(T, σ)` on the leaves `TreeLeaf hT ρ` of `(T, ρ)` with leaf
coloring `σ`: there is an arc `x → y` when `σ x ≠ σ y` and `lca hT ρ x.1 z.1` is an ancestor of
`lca hT ρ x.1 y.1` for every leaf `z` of color `σ z = σ y`. -/
def bestMatchDigraph (hT : T.IsTree) (ρ : W) (σ : TreeLeaf hT ρ → S) :
    Digraph (TreeLeaf hT ρ) where
  Adj x y := σ x ≠ σ y ∧ ∀ z : TreeLeaf hT ρ, σ z = σ y →
    hT.IsAncestor ρ (lca hT ρ x.1 z.1) (lca hT ρ x.1 y.1)

theorem bestMatchDigraph_def (hT : T.IsTree) (ρ : W) (σ : TreeLeaf hT ρ → S) :
    bestMatchDigraph hT ρ σ = ⟨fun x y ↦ σ x ≠ σ y ∧ ∀ z : TreeLeaf hT ρ, σ z = σ y →
      hT.IsAncestor ρ (lca hT ρ x.1 z.1) (lca hT ρ x.1 y.1)⟩ := by rfl

@[simp, grind =]
theorem bestMatchDigraph_adj (hT : T.IsTree) (ρ : W)
    (σ : TreeLeaf hT ρ → S) (x y : TreeLeaf hT ρ) :
    (bestMatchDigraph hT ρ σ).Adj x y ↔ σ x ≠ σ y ∧ ∀ z : TreeLeaf hT ρ, σ z = σ y →
      hT.IsAncestor ρ (lca hT ρ x.1 z.1) (lca hT ρ x.1 y.1) := .rfl

/-- Every best match digraph `BMG(T, σ)` is loopless. -/
theorem isLoopless_bestMatchDigraph (hT : T.IsTree) (ρ : W) (σ : TreeLeaf hT ρ → S) :
    (bestMatchDigraph hT ρ σ).IsLoopless :=
  Digraph.isLoopless_iff.mpr fun _ h ↦ (bestMatchDigraph_adj hT ρ σ _ _).mp h |>.1 rfl

/-- A map `uT : TreeLeaf hT ρ → S → W` is a truncation map on `(T, ρ, σ)` if `uT x s` lies on the
unique path `ρ ↝ x.1` (`hT.IsAncestor ρ (uT x s) x.1`) and `uT x (σ x) = x.1`. -/
def IsTruncationMap (hT : T.IsTree) (ρ : W) (σ : TreeLeaf hT ρ → S)
    (uT : TreeLeaf hT ρ → S → W) : Prop :=
  (∀ x : TreeLeaf hT ρ, ∀ s : S, hT.IsAncestor ρ (uT x s) x.1) ∧
    ∀ x : TreeLeaf hT ρ, uT x (σ x) = x.1

theorem isTruncationMap_def (hT : T.IsTree) (ρ : W) (σ : TreeLeaf hT ρ → S)
    (uT : TreeLeaf hT ρ → S → W) :
    IsTruncationMap hT ρ σ uT = ((∀ x : TreeLeaf hT ρ, ∀ s : S, hT.IsAncestor ρ (uT x s) x.1) ∧
      ∀ x : TreeLeaf hT ρ, uT x (σ x) = x.1) := by rfl

@[simp, grind =]
theorem isTruncationMap_iff (hT : T.IsTree) {ρ : W} {σ : TreeLeaf hT ρ → S}
    {uT : TreeLeaf hT ρ → S → W} :
    IsTruncationMap hT ρ σ uT ↔ (∀ x : TreeLeaf hT ρ, ∀ s : S, hT.IsAncestor ρ (uT x s) x.1) ∧
      ∀ x : TreeLeaf hT ρ, uT x (σ x) = x.1 := .rfl

/-- Trivial root truncation map sending `(x, σ x)` to `x.1` and `(x, s)` (`s ≠ σ x`) to `ρ`. -/
noncomputable def rootTruncationMap (hT : T.IsTree) (ρ : W) (σ : TreeLeaf hT ρ → S) :
    TreeLeaf hT ρ → S → W := by
  classical exact fun x s ↦ if s = σ x then x.1 else ρ

/-- `rootTruncationMap hT ρ σ` is a valid truncation map. -/
theorem isTruncationMap_rootTruncationMap (hT : T.IsTree) (ρ : W) (σ : TreeLeaf hT ρ → S) :
    IsTruncationMap hT ρ σ (rootTruncationMap hT ρ σ) := by
  classical
  rw [isTruncationMap_iff]
  refine ⟨fun x s ↦ ?_, fun x ↦ by simp [rootTruncationMap]⟩
  dsimp only [rootTruncationMap]; split_ifs
  · exact hT.isAncestor_refl ρ x.1
  · exact hT.isAncestor_root ρ x.1

/-- Sink-truncation map associated to a subset `M : Set (TreeLeaf hT ρ)` of leaves: leaves in `M`
are truncated to themselves on all colors (making them sinks), while leaves outside `M` use root
truncation `ρ` on opposite colors. -/
noncomputable def sinkTruncationMap (hT : T.IsTree) (ρ : W) (σ : TreeLeaf hT ρ → S)
    (M : Set (TreeLeaf hT ρ)) : TreeLeaf hT ρ → S → W := by
  classical exact fun x s ↦ if s = σ x ∨ x ∈ M then x.1 else ρ

/-- Every `sinkTruncationMap hT ρ σ M` is a valid truncation map. -/
theorem isTruncationMap_sinkTruncationMap (hT : T.IsTree) (ρ : W) (σ : TreeLeaf hT ρ → S)
    (M : Set (TreeLeaf hT ρ)) :
    IsTruncationMap hT ρ σ (sinkTruncationMap hT ρ σ M) := by
  classical
  rw [isTruncationMap_iff]
  refine ⟨fun x s ↦ ?_, fun x ↦ by simp [sinkTruncationMap]⟩
  dsimp only [sinkTruncationMap]; split_ifs
  · exact hT.isAncestor_refl ρ x.1
  · exact hT.isAncestor_root ρ x.1

/-- The quasi-best match digraph `qBMG(T, σ, u_T)` on `TreeLeaf hT ρ`: there is an arc `x → y`
when `y` is a best match of `x` in `BMG(T, σ)` and `uT x (σ y)` is an ancestor of
`lca hT ρ x.1 y.1` (`\mathrm{lca}_T(x, y) ≼ u_T(x, σ(y))`). -/
def quasiBestMatchDigraph (hT : T.IsTree) (ρ : W) (σ : TreeLeaf hT ρ → S)
    (uT : TreeLeaf hT ρ → S → W) : Digraph (TreeLeaf hT ρ) where
  Adj x y := (bestMatchDigraph hT ρ σ).Adj x y ∧ hT.IsAncestor ρ (uT x (σ y)) (lca hT ρ x.1 y.1)

theorem quasiBestMatchDigraph_def (hT : T.IsTree) (ρ : W) (σ : TreeLeaf hT ρ → S)
    (uT : TreeLeaf hT ρ → S → W) :
    quasiBestMatchDigraph hT ρ σ uT = ⟨fun x y ↦ (bestMatchDigraph hT ρ σ).Adj x y ∧
      hT.IsAncestor ρ (uT x (σ y)) (lca hT ρ x.1 y.1)⟩ := by rfl

@[simp, grind =]
theorem quasiBestMatchDigraph_adj (hT : T.IsTree) (ρ : W)
    (σ : TreeLeaf hT ρ → S) (uT : TreeLeaf hT ρ → S → W) (x y : TreeLeaf hT ρ) :
    (quasiBestMatchDigraph hT ρ σ uT).Adj x y ↔
      (bestMatchDigraph hT ρ σ).Adj x y ∧ hT.IsAncestor ρ (uT x (σ y)) (lca hT ρ x.1 y.1) := .rfl

/-- Every quasi-best match digraph is a spanning subdigraph of `bestMatchDigraph`. -/
theorem quasiBestMatchDigraph_le_bestMatchDigraph (hT : T.IsTree) (ρ : W)
    (σ : TreeLeaf hT ρ → S) (uT : TreeLeaf hT ρ → S → W) :
    quasiBestMatchDigraph hT ρ σ uT ≤ bestMatchDigraph hT ρ σ :=
  fun _ _ h ↦ ((quasiBestMatchDigraph_adj hT ρ σ uT _ _).mp h).1

/-- Under `rootTruncationMap hT ρ σ`, `quasiBestMatchDigraph` coincides with `bestMatchDigraph`. -/
@[simp]
theorem quasiBestMatchDigraph_rootTruncationMap (hT : T.IsTree) (ρ : W)
    (σ : TreeLeaf hT ρ → S) :
    quasiBestMatchDigraph hT ρ σ (rootTruncationMap hT ρ σ) = bestMatchDigraph hT ρ σ := by
  classical
  ext x y
  simp only [quasiBestMatchDigraph_adj, bestMatchDigraph_adj, rootTruncationMap,
    and_iff_left_iff_imp]
  intro hxy; simp [hxy.1.symm]

/-- Sink-truncation property: if `uT x s = x.1` for every `s ≠ σ x`, then leaf `x` is a sink in
`quasiBestMatchDigraph hT ρ σ uT`. -/
theorem isSink_quasiBestMatchDigraph_of_eq_leaf (hT : T.IsTree) {ρ : W}
    {σ : TreeLeaf hT ρ → S} {uT : TreeLeaf hT ρ → S → W} {x : TreeLeaf hT ρ}
    (hx : ∀ s : S, s ≠ σ x → uT x s = x.1) :
    (quasiBestMatchDigraph hT ρ σ uT).IsSink x := by
  rw [Digraph.isSink_iff]; intro y hy
  obtain ⟨hbmg, htrunc⟩ := (quasiBestMatchDigraph_adj hT ρ σ uT x y).mp hy
  obtain ⟨hne, -⟩ := (bestMatchDigraph_adj hT ρ σ x y).mp hbmg
  rw [hx (σ y) hne.symm] at htrunc
  have hxy_anc : hT.IsAncestor ρ x.1 y.1 :=
    hT.isAncestor_trans htrunc (isAncestor_lca_right hT ρ x.1 y.1)
  have hxy_ne : y.1 ≠ x.1 := fun h ↦ hne (Subtype.ext h.symm ▸ rfl)
  obtain ⟨c, ⟨hxc, -⟩, -⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := ρ) (u := x.1) (v := y.1)).mp ⟨hxy_anc, hxy_ne⟩
  exact Set.eq_empty_iff_forall_notMem.mp x.2 c hxc

/-- Explicit arc characterization under `sinkTruncationMap`: `x → y` is an arc iff `x ∉ M` and
`x → y` is an arc of `bestMatchDigraph hT ρ σ`. -/
theorem quasiBestMatchDigraph_sinkTruncationMap_adj (hT : T.IsTree) (ρ : W)
    (σ : TreeLeaf hT ρ → S) (M : Set (TreeLeaf hT ρ)) (x y : TreeLeaf hT ρ) :
    (quasiBestMatchDigraph hT ρ σ (sinkTruncationMap hT ρ σ M)).Adj x y ↔
      x ∉ M ∧ (bestMatchDigraph hT ρ σ).Adj x y := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨hxM, hbmg⟩ ↦ ?_⟩
  · have hbmg := ((quasiBestMatchDigraph_adj hT ρ σ _ x y).mp h).1
    refine ⟨fun hxM ↦ ?_, hbmg⟩
    have hsink : (quasiBestMatchDigraph hT ρ σ (sinkTruncationMap hT ρ σ M)).IsSink x :=
      isSink_quasiBestMatchDigraph_of_eq_leaf hT fun s _ ↦ by simp [sinkTruncationMap, hxM]
    exact Digraph.isSink_iff.mp hsink y h
  · rw [quasiBestMatchDigraph_adj]
    obtain ⟨hne, -⟩ := (bestMatchDigraph_adj hT ρ σ x y).mp hbmg
    exact ⟨hbmg, by simp [sinkTruncationMap, hne.symm, hxM]⟩

private lemma quasiBestMatchDigraph_adj_congr (hT : T.IsTree) {ρ : W} {σ : TreeLeaf hT ρ → S}
    {uT : TreeLeaf hT ρ → S → W} {x y₁ y₂ : TreeLeaf hT ρ}
    (hadj : (quasiBestMatchDigraph hT ρ σ uT).Adj x y₁)
    (hcol : σ y₂ = σ y₁) (hlca : lca hT ρ x.1 y₂.1 = lca hT ρ x.1 y₁.1) :
    (quasiBestMatchDigraph hT ρ σ uT).Adj x y₂ := by
  rw [quasiBestMatchDigraph_adj, bestMatchDigraph_adj] at hadj ⊢
  rcases hadj with ⟨⟨hne, hall⟩, htrunc⟩
  exact ⟨⟨hcol ▸ hne, fun z hz ↦ hlca ▸ hall z (hz.trans hcol)⟩, by rwa [hcol, hlca]⟩

/-- For any rooted tree `(T, ρ)`, two-coloring `σ : TreeLeaf hT ρ → Bool`, and vertex assignment
`uT : TreeLeaf hT ρ → Bool → W`, the quasi-best match digraph `quasiBestMatchDigraph hT ρ σ uT`
is a `2-qBMG`. -/
theorem isTwoQBMG_quasiBestMatchDigraph (hT : T.IsTree) (ρ : W)
    (σ : TreeLeaf hT ρ → Bool) (uT : TreeLeaf hT ρ → Bool → W) :
    IsTwoQBMG (quasiBestMatchDigraph hT ρ σ uT) := by
  set D := quasiBestMatchDigraph hT ρ σ uT
  have ⟨hloop, hbip⟩ : D.IsLoopless ∧ D.toSimpleGraphInclusive.IsBipartite :=
    isLoopless_and_isBipartite_iff_exists_bool_coloring.mpr
      ⟨σ, fun _ _ h ↦ ((bestMatchDigraph_adj hT ρ σ _ _).mp
        ((quasiBestMatchDigraph_adj hT ρ σ uT _ _).mp h).1).1⟩
  refine isTwoQBMG_iff.mpr ⟨hloop, hbip, ?_, ?_, ?_⟩
  · rw [satisfiesN1_iff_of_isLoopless_of_isBipartite hloop hbip]
    intro u t w v hut htw hvw
    obtain ⟨hb_ut, -⟩ := (quasiBestMatchDigraph_adj hT ρ σ uT u t).mp hut
    obtain ⟨hb_tw, -⟩ := (quasiBestMatchDigraph_adj hT ρ σ uT t w).mp htw
    obtain ⟨hb_vw, -⟩ := (quasiBestMatchDigraph_adj hT ρ σ uT v w).mp hvw
    rw [bestMatchDigraph_adj] at hb_ut hb_tw hb_vw
    have hcuw : σ u = σ w := bool_eq_of_ne_of_ne_phylo hb_ut.1 hb_tw.1
    have hcvt : σ v = σ t := bool_eq_of_ne_of_ne_phylo hb_vw.1 hb_tw.1.symm
    have hut_uv : hT.IsAncestor ρ (lca hT ρ u.1 v.1) (lca hT ρ u.1 t.1) := hb_ut.2 v hcvt
    have htw_ut : hT.IsAncestor ρ (lca hT ρ u.1 t.1) (lca hT ρ t.1 w.1) := by
      rw [lca_comm hT ρ u.1 t.1]; exact hb_tw.2 u hcuw
    have hut_w : hT.IsAncestor ρ (lca hT ρ u.1 t.1) w.1 :=
      hT.isAncestor_trans htw_ut (isAncestor_lca_right hT ρ t.1 w.1)
    by_cases hbranch : hT.IsAncestor ρ (lca hT ρ u.1 t.1) (lca hT ρ v.1 w.1)
    · have hut_v : hT.IsAncestor ρ (lca hT ρ u.1 t.1) v.1 :=
        hT.isAncestor_trans hbranch (isAncestor_lca_left hT ρ v.1 w.1)
      have hlca_eq : lca hT ρ u.1 v.1 = lca hT ρ u.1 t.1 :=
        hT.isAncestor_antisymm hut_uv
          ((isAncestor_lca_iff hT).mpr ⟨isAncestor_lca_left hT ρ u.1 t.1, hut_v⟩)
      exact .inl (quasiBestMatchDigraph_adj_congr hT hut hcvt hlca_eq)
    · have hvw_ut : hT.IsAncestor ρ (lca hT ρ v.1 w.1) (lca hT ρ u.1 t.1) :=
        (isAncestor_total_of_isAncestor hT hut_w
          (isAncestor_lca_right hT ρ v.1 w.1)).resolve_left hbranch
      have hut_uw : hT.IsAncestor ρ (lca hT ρ u.1 t.1) (lca hT ρ u.1 w.1) :=
        (isAncestor_lca_iff hT).mpr ⟨isAncestor_lca_left hT ρ u.1 t.1, hut_w⟩
      have hvw_uw : hT.IsAncestor ρ (lca hT ρ w.1 v.1) (lca hT ρ w.1 u.1) := by
        rw [lca_comm hT ρ w.1 v.1, lca_comm hT ρ w.1 u.1]
        exact hT.isAncestor_trans hvw_ut hut_uw
      have hne : lca hT ρ w.1 v.1 ≠ lca hT ρ w.1 u.1 := by
        rw [lca_comm hT ρ w.1 v.1, lca_comm hT ρ w.1 u.1]
        exact fun heq ↦ hbranch (heq ▸ hut_uw)
      have hlca_eq : lca hT ρ v.1 u.1 = lca hT ρ v.1 w.1 := by
        rw [lca_comm hT ρ v.1 u.1, lca_comm hT ρ v.1 w.1]
        exact lca_eq_of_strict_isAncestor_lca hT hvw_uw hne
      exact .inr (quasiBestMatchDigraph_adj_congr hT hvw hcuw hlca_eq)
  · rw [isBitransitive_iff]; intro u v w t huv hvw hwt
    obtain ⟨hb_uv, -⟩ := (quasiBestMatchDigraph_adj hT ρ σ uT u v).mp huv
    obtain ⟨hb_vw, -⟩ := (quasiBestMatchDigraph_adj hT ρ σ uT v w).mp hvw
    obtain ⟨hb_wt, -⟩ := (quasiBestMatchDigraph_adj hT ρ σ uT w t).mp hwt
    rw [bestMatchDigraph_adj] at hb_uv hb_vw hb_wt
    have hcuw : σ u = σ w := bool_eq_of_ne_of_ne_phylo hb_uv.1 hb_vw.1
    have hctv : σ t = σ v := (bool_eq_of_ne_of_ne_phylo hb_vw.1 hb_wt.1).symm
    have h1 : hT.IsAncestor ρ (lca hT ρ u.1 t.1) (lca hT ρ u.1 v.1) := hb_uv.2 t hctv
    have h2 : hT.IsAncestor ρ (lca hT ρ u.1 v.1) (lca hT ρ v.1 w.1) := by
      rw [lca_comm hT ρ u.1 v.1]; exact hb_vw.2 u hcuw
    have h3 : hT.IsAncestor ρ (lca hT ρ v.1 w.1) (lca hT ρ w.1 t.1) := by
      rw [lca_comm hT ρ v.1 w.1]; exact hb_wt.2 v hctv.symm
    have huv_t : hT.IsAncestor ρ (lca hT ρ u.1 v.1) t.1 :=
      hT.isAncestor_trans (hT.isAncestor_trans h2 h3) (isAncestor_lca_right hT ρ w.1 t.1)
    have hlca_eq : lca hT ρ u.1 t.1 = lca hT ρ u.1 v.1 :=
      hT.isAncestor_antisymm h1
        ((isAncestor_lca_iff hT).mpr ⟨isAncestor_lca_left hT ρ u.1 v.1, huv_t⟩)
    exact quasiBestMatchDigraph_adj_congr hT huv hctv hlca_eq
  · rw [satisfiesN3_iff_forall]; intro u v w huw hvw
    have hstep : ∀ {a b : TreeLeaf hT ρ}, D.Adj a w → D.Adj b w →
        hT.IsAncestor ρ (lca hT ρ b.1 w.1) (lca hT ρ a.1 w.1) →
        ∀ y : TreeLeaf hT ρ, D.Adj a y → D.Adj b y := by
      intro a b haw hbw hanc y hay
      obtain ⟨hb_aw, -⟩ := (quasiBestMatchDigraph_adj hT ρ σ uT a w).mp haw
      obtain ⟨hb_bw, -⟩ := (quasiBestMatchDigraph_adj hT ρ σ uT b w).mp hbw
      obtain ⟨hb_ay, -⟩ := (quasiBestMatchDigraph_adj hT ρ σ uT a y).mp hay
      rw [bestMatchDigraph_adj] at hb_aw hb_bw hb_ay
      have hcyw : σ y = σ w := bool_eq_of_ne_of_ne_phylo hb_ay.1.symm hb_aw.1
      have hlaw : lca hT ρ a.1 y.1 = lca hT ρ a.1 w.1 :=
        hT.isAncestor_antisymm (hb_aw.2 y hcyw) (hb_ay.2 w hcyw.symm)
      have hbw_y : hT.IsAncestor ρ (lca hT ρ b.1 w.1) y.1 :=
        hT.isAncestor_trans (hlaw ▸ hanc) (isAncestor_lca_right hT ρ a.1 y.1)
      have hlbw : lca hT ρ b.1 y.1 = lca hT ρ b.1 w.1 :=
        hT.isAncestor_antisymm (hb_bw.2 y hcyw)
          ((isAncestor_lca_iff hT).mpr ⟨isAncestor_lca_left hT ρ b.1 w.1, hbw_y⟩)
      exact quasiBestMatchDigraph_adj_congr hT hbw hcyw hlbw
    rcases isAncestor_total_of_isAncestor hT
        (isAncestor_lca_right hT ρ v.1 w.1) (isAncestor_lca_right hT ρ u.1 w.1) with hvu | huv
    · exact .inl (hstep huw hvw hvu)
    · exact .inr (hstep hvw huw huv)

/-- For any rooted tree `(T, ρ)` and leaf two-coloring `σ : TreeLeaf hT ρ → Bool`, the best match
digraph `bestMatchDigraph hT ρ σ` is a `2-qBMG`. -/
theorem isTwoQBMG_bestMatchDigraph (hT : T.IsTree) (ρ : W) (σ : TreeLeaf hT ρ → Bool) :
    IsTwoQBMG (bestMatchDigraph hT ρ σ) := by
  rw [← quasiBestMatchDigraph_rootTruncationMap hT ρ σ]
  exact isTwoQBMG_quasiBestMatchDigraph hT ρ σ (rootTruncationMap hT ρ σ)

/-- On any rooted tree with finitely many leaves and a surjective leaf coloring `σ` onto a
nontrivial color set `S`, no leaf is a sink of `bestMatchDigraph hT ρ σ`. -/
theorem not_isSink_bestMatchDigraph (hT : T.IsTree) (ρ : W)
    [Finite (TreeLeaf hT ρ)] [Nontrivial S] {σ : TreeLeaf hT ρ → S} (hσ : Surjective σ)
    (x : TreeLeaf hT ρ) : ¬ (bestMatchDigraph hT ρ σ).IsSink x := by
  classical
  obtain ⟨s, hs⟩ := exists_ne (σ x)
  obtain ⟨y₀, hy₀⟩ := hσ s
  let A : Finset (TreeLeaf hT ρ) := (Set.toFinite {y : TreeLeaf hT ρ | σ y = s}).toFinset
  have hA : A.Nonempty := ⟨y₀, (Set.Finite.mem_toFinset _).mpr hy₀⟩
  obtain ⟨y, hyA, hymax⟩ := A.exists_max_image (fun z ↦ T.vertexLength ρ (lca hT ρ x.1 z.1)) hA
  have hcy : σ y = s := (Set.Finite.mem_toFinset _).mp hyA
  rw [Digraph.isSink_iff]; intro hsink
  refine hsink y ((bestMatchDigraph_adj hT ρ σ x y).mpr ⟨hcy ▸ hs.symm, fun z hz ↦ ?_⟩)
  have hle : T.vertexLength ρ (lca hT ρ x.1 z.1) ≤ T.vertexLength ρ (lca hT ρ x.1 y.1) :=
    hymax z ((Set.Finite.mem_toFinset _).mpr (hz.trans hcy))
  rcases isAncestor_lca_or_isAncestor_lca hT ρ x.1 z.1 y.1 with hzy | hyz
  · exact hzy
  · by_cases heq : lca hT ρ x.1 y.1 = lca hT ρ x.1 z.1
    · exact heq ▸ hT.isAncestor_refl ρ _
    · exact (Nat.not_lt.mpr hle (hT.vertexLength_lt_of_isAncestor_ne hyz heq)).elim

/-- On any rooted tree `(T, ρ)` with finitely many leaves and a surjective two-coloring
`σ : TreeLeaf hT ρ → Bool`, the best match digraph `bestMatchDigraph hT ρ σ` is a `2-BMG`. -/
theorem isTwoBMG_bestMatchDigraph (hT : T.IsTree) (ρ : W) [Finite (TreeLeaf hT ρ)]
    {σ : TreeLeaf hT ρ → Bool} (hσ : Surjective σ) :
    IsTwoBMG (bestMatchDigraph hT ρ σ) :=
  isTwoBMG_iff.mpr ⟨isTwoQBMG_bestMatchDigraph hT ρ σ, not_isSink_bestMatchDigraph hT ρ hσ⟩

/-- A digraph `D : Digraph V` is explained as a 2-colored best match graph (`BMG`) by a finite
rooted phylogenetic tree if there exist `m : ℕ`, a tree `T : SimpleGraph (Fin m)`, root `ρ`, and
surjective two-coloring `σ : TreeLeaf hT ρ → Bool` with `IsPhylogeneticRootedTree hT ρ` and
`Nonempty (D.Iso (bestMatchDigraph hT ρ σ))`. -/
def IsExplainedByTwoBMG (D : Digraph V) : Prop :=
  ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (ρ : Fin m) (σ : TreeLeaf hT ρ → Bool),
    IsPhylogeneticRootedTree hT ρ ∧ Surjective σ ∧ Nonempty (D.Iso (bestMatchDigraph hT ρ σ))

theorem isExplainedByTwoBMG_def (D : Digraph V) :
    IsExplainedByTwoBMG D = ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (ρ : Fin m)
      (σ : TreeLeaf hT ρ → Bool),
      IsPhylogeneticRootedTree hT ρ ∧ Surjective σ ∧
        Nonempty (D.Iso (bestMatchDigraph hT ρ σ)) := by rfl

@[simp, grind =]
theorem isExplainedByTwoBMG_iff {D : Digraph V} :
    IsExplainedByTwoBMG D ↔ ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (ρ : Fin m)
      (σ : TreeLeaf hT ρ → Bool),
      IsPhylogeneticRootedTree hT ρ ∧ Surjective σ ∧
        Nonempty (D.Iso (bestMatchDigraph hT ρ σ)) :=
  ⟨id, id⟩

/-- A digraph `D : Digraph V` is explained as a 2-colored quasi-best match graph (`qBMG`) by a
finite rooted phylogenetic tree and truncation map if there exist `m : ℕ`, a tree
`T : SimpleGraph (Fin m)`, root `ρ`, surjective two-coloring `σ : TreeLeaf hT ρ → Bool`, and
truncation map `uT` with `IsPhylogeneticRootedTree hT ρ`, `IsTruncationMap hT ρ σ uT`, and
`Nonempty (D.Iso (quasiBestMatchDigraph hT ρ σ uT))`. -/
def IsExplainedByTwoQBMG (D : Digraph V) : Prop :=
  ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (ρ : Fin m) (σ : TreeLeaf hT ρ → Bool)
    (uT : TreeLeaf hT ρ → Bool → Fin m),
    IsPhylogeneticRootedTree hT ρ ∧ Surjective σ ∧ IsTruncationMap hT ρ σ uT ∧
      Nonempty (D.Iso (quasiBestMatchDigraph hT ρ σ uT))

theorem isExplainedByTwoQBMG_def (D : Digraph V) :
    IsExplainedByTwoQBMG D = ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (ρ : Fin m)
      (σ : TreeLeaf hT ρ → Bool) (uT : TreeLeaf hT ρ → Bool → Fin m),
      IsPhylogeneticRootedTree hT ρ ∧ Surjective σ ∧ IsTruncationMap hT ρ σ uT ∧
        Nonempty (D.Iso (quasiBestMatchDigraph hT ρ σ uT)) := by rfl

@[simp, grind =]
theorem isExplainedByTwoQBMG_iff {D : Digraph V} :
    IsExplainedByTwoQBMG D ↔ ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (ρ : Fin m)
      (σ : TreeLeaf hT ρ → Bool) (uT : TreeLeaf hT ρ → Bool → Fin m),
      IsPhylogeneticRootedTree hT ρ ∧ Surjective σ ∧ IsTruncationMap hT ρ σ uT ∧
        Nonempty (D.Iso (quasiBestMatchDigraph hT ρ σ uT)) :=
  ⟨id, id⟩

/-- Every digraph explained as `BMG(T, σ)` by a finite rooted phylogenetic tree with surjective
2-coloring is a `2-BMG`. -/
theorem IsExplainedByTwoBMG.isTwoBMG {D : Digraph V} (h : IsExplainedByTwoBMG D) : IsTwoBMG D := by
  obtain ⟨m, T, hT, ρ, σ, -, hσ, ⟨φ⟩⟩ := isExplainedByTwoBMG_iff.mp h
  exact (isTwoBMG_iff_of_iso φ).mpr (isTwoBMG_bestMatchDigraph hT ρ hσ)

/-- Every digraph explained as `BMG(T, σ)` is also explained as `qBMG(T, σ, u_T)` via root
truncation. -/
theorem IsExplainedByTwoBMG.isExplainedByTwoQBMG {D : Digraph V} (h : IsExplainedByTwoBMG D) :
    IsExplainedByTwoQBMG D := by
  obtain ⟨m, T, hT, ρ, σ, hphylo, hσ, ⟨φ⟩⟩ := isExplainedByTwoBMG_iff.mp h
  refine isExplainedByTwoQBMG_iff.mpr
    ⟨m, T, hT, ρ, σ, rootTruncationMap hT ρ σ, hphylo, hσ,
      isTruncationMap_rootTruncationMap hT ρ σ, ?_⟩
  rw [quasiBestMatchDigraph_rootTruncationMap]; exact ⟨φ⟩

/-- Every digraph explained as `qBMG(T, σ, u_T)` by a rooted phylogenetic tree and truncation map
is a `2-qBMG`. -/
theorem IsExplainedByTwoQBMG.isTwoQBMG {D : Digraph V} (h : IsExplainedByTwoQBMG D) :
    IsTwoQBMG D := by
  obtain ⟨m, T, hT, ρ, σ, uT, -, -, -, ⟨φ⟩⟩ := isExplainedByTwoQBMG_iff.mp h
  exact (isTwoQBMG_iff_of_iso φ).mpr (isTwoQBMG_quasiBestMatchDigraph hT ρ σ uT)

end BestMatchAndQuasiBestMatch

end Papers.arxiv_2408_09997
