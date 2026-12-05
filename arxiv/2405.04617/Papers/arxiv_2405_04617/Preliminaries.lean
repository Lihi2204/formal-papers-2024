module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tara Abrishami, Marcin Briański, Jadwiga
   Czyżewska, Rose McCarty, Martin Milanič, Paweł Rzążewski, Bartosz Walczak, "Excluding a
   Clique or a Biclique in Graphs of Bounded Induced Matching Treewidth", arXiv:2405.04617,
   https://arxiv.org/abs/2405.04617, DOI: https://doi.org/10.1137/24m1659960. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import Mathlib.Algebra.Polynomial.Eval.Defs

import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
import PaperLib.Combinatorics.StructuralDecomposition.TreeMedian

/-!
# Preliminaries, Induced Matching Treewidth, Biclique Evaluations, and $t$-Obstructions

This module formalizes under standard Lean axioms the foundational definitions, graph invariants,
structural decomposition lemmas, complete-bipartite evaluations, graph-class predicates, and
$t$-obstruction constructions from `arXiv:2405.04617`:

1. **Vertex and set neighborhoods**: closed vertex neighborhoods $N_G[v]$, closed set neighborhoods
   $N_G[X]$, and open set neighborhoods $N_G(X) = N_G[X] \setminus X$, together with disjointness,
   independent-set union formulas, induced-independence subadditivity, and
   $\alpha(G[N_G[v]]) = \max(1, \alpha(G[N_G(v)]))$.
2. **König's matching identity for bipartite graphs**: Gallai's identity
   $\tau(G) + \alpha(G) = |V(G)|$ on finite graphs and $\nu(G) = |V(G)| - \alpha(G)$ on finite
   bipartite graphs.
3. **Touching induced matchings, $\alpha(\mathcal{T})$, $\mu(\mathcal{T})$,
   $\mathrm{tree}\text{-}\alpha(G)$, and $\mathrm{tree}\text{-}\mu(G)$**: touching edge sets,
   maximum touching induced-matching size, bag-independence and bag-matching widths, finite
   attainment, finite-subtree pruning from arbitrary index trees, isomorphism invariance,
   induced-subgraph monotonicity, zero/edgeless characterizations, and
   $\mathrm{tree}\text{-}\alpha(G) \le 1 \iff G$ is chordal.
4. **Comparison $\mu(\mathcal{T}) \le \alpha(\mathcal{T})$ and
   $\mathrm{tree}\text{-}\mu(G) \le \mathrm{tree}\text{-}\alpha(G)$**: endpoint extraction from
   touching induced matchings into independent bag subsets.
5. **Complete bipartite evaluations**: the Helly/median bag containment lemma forcing every tree
   decomposition of a graph with complete cross-edges between $B$ and $C$ to contain $B$ or $C$ in
   a single bag, giving $\mathrm{tree}\text{-}\alpha(K_{t,t}) = t$ and
   $\mathrm{tree}\text{-}\mu(K_{t,t}) = 1$ ($t \ge 1$).
6. **Graph-class predicates and $t$-obstructions**: functional equivalence on a graph class,
   bounded $\mathrm{tree}\text{-}\mu$ and $\mathrm{tree}\text{-}\alpha$ classes, $\chi$-bounded and
   polynomially $\chi$-bounded classes, and $t$-obstructions with induced $K_{t,t}$ containment,
   $\mathrm{tree}\text{-}\mu(G) \ge t$, and canonical realizations for every $t$.

## Main declarations

* Neighborhoods: `closedVertexNeighborhood`, `closedNeighborhood`, `openNeighborhood`,
  `openNeighborhood_eq_biUnion_of_isIndepSet`, `indepNum_induce_closedVertexNeighborhood_eq`,
  `indepNum_induce_closedVertexNeighborhood_le`.
* König's identity: `vertexCoverNum_add_indepNum_eq_natCard`,
  `matchingNumber_eq_natCard_sub_indepNum_of_isBipartite`.
* Decomposition invariants: `Touches`, `touchingMatchingNum`, `decompIndepNum`,
  `decompMatchingWidth`, `HasTreeAlphaLe`, `treeAlpha`, `HasTreeMuLe`, `treeMu`,
  `treeAlpha_le_decompIndepNum`, `treeMu_le_decompMatchingWidth`,
  `treeAlpha_le_one_iff_isChordal`, `treeAlpha_eq_one_iff_isChordal`,
  `decompMatchingWidth_le_decompIndepNum`, `treeMu_le_treeAlpha`.
* Complete bipartite evaluations: `exists_left_or_right_subset_bag`,
  `treeAlpha_completeBipartiteGraph`, `treeMu_completeBipartiteGraph`.
* Graph classes and $t$-obstructions: `AreFunctionallyEquivalentOn`, `HasBoundedTreeMuClass`,
  `HasBoundedTreeAlphaClass`, `IsChiBoundedClass`, `IsPolynomiallyChiBoundedClass`,
  `IsTObstruction`, `completeBipartiteGraph_isIndContained_of_isTObstruction`,
  `le_treeMu_of_isTObstruction`, `canonicalTObstruction`, `isTObstruction_canonicalTObstruction`,
  `treeMu_canonicalTObstruction`.

## Source correspondence

Corresponds to `arXiv:2405.04617`:
* `prelim.tex` lines 7–9 — `closedVertexNeighborhood`, `closedNeighborhood`, `openNeighborhood`.
* `prelim.tex` line 16 — `vertexCoverNum_add_indepNum_eq_natCard`,
  `matchingNumber_eq_natCard_sub_indepNum_of_isBipartite`.
* `prelim.tex` lines 38–43 and `intro.tex` lines 11–13, 21–27 — `Touches`, `touchingMatchingNum`,
  `decompIndepNum`, `decompMatchingWidth`, `HasTreeAlphaLe`, `treeAlpha`, `HasTreeMuLe`, `treeMu`,
  `treeAlpha_le_one_iff_isChordal`, `treeAlpha_eq_one_iff_isChordal`,
  `touchingMatchingNum_le_indepNum_induce`, `decompMatchingWidth_le_decompIndepNum`,
  `treeMu_le_treeAlpha`.
* `intro.tex` lines 18 and 29 — `exists_left_or_right_subset_bag`,
  `treeAlpha_completeBipartiteGraph`, `treeMu_completeBipartiteGraph`.
* `intro.tex` lines 43, 57 and `open.tex` lines 19–21, 35, 40 — `AreFunctionallyEquivalentOn`,
  `HasBoundedTreeMuClass`, `HasBoundedTreeAlphaClass`, `IsChiBoundedClass`,
  `IsPolynomiallyChiBoundedClass`, `IsTObstruction`,
  `completeBipartiteGraph_isIndContained_of_isTObstruction`, `le_treeMu_of_isTObstruction`,
  `canonicalTObstruction`, `isTObstruction_canonicalTObstruction`, `treeMu_canonicalTObstruction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_04617

open scoped SimpleGraph

/-! ### 1. Vertex and Set Neighborhoods -/

section Neighborhoods

variable {V : Type*}

/-- The closed neighborhood $N_G[v] = N_G(v) \cup \{v\}$ of a vertex `v` in `G`. -/
def closedVertexNeighborhood (G : SimpleGraph V) (v : V) : Set V := G.neighborSet v ∪ {v}
/-- Definitional expansion of `closedVertexNeighborhood`. -/
lemma closedVertexNeighborhood_def (G : SimpleGraph V) (v : V) :
    closedVertexNeighborhood G v = G.neighborSet v ∪ {v} := rfl
/-- Membership characterization for `closedVertexNeighborhood`. -/
@[simp, grind =] lemma mem_closedVertexNeighborhood_iff {G : SimpleGraph V} {v w : V} :
    w ∈ closedVertexNeighborhood G v ↔ G.Adj v w ∨ w = v := by
  simp [closedVertexNeighborhood, or_comm]
/-- Every vertex belongs to its own closed neighborhood. -/
lemma self_mem_closedVertexNeighborhood (G : SimpleGraph V) (v : V) :
    v ∈ closedVertexNeighborhood G v := Or.inr rfl
/-- The open neighborhood of `v` is contained in its closed neighborhood. -/
lemma neighborSet_subset_closedVertexNeighborhood (G : SimpleGraph V) (v : V) :
    G.neighborSet v ⊆ closedVertexNeighborhood G v := Set.subset_union_left

/-- The closed neighborhood $N_G[X] = \bigcup_{v \in X} N_G[v]$ of a vertex subset `X`. -/
def closedNeighborhood (G : SimpleGraph V) (X : Set V) : Set V :=
  ⋃ v ∈ X, closedVertexNeighborhood G v
/-- Definitional expansion of `closedNeighborhood`. -/
lemma closedNeighborhood_def (G : SimpleGraph V) (X : Set V) :
    closedNeighborhood G X = ⋃ v ∈ X, closedVertexNeighborhood G v := rfl
/-- Membership characterization for `closedNeighborhood`: `w ∈ N_G[X]` iff `w ∈ X` or `w` is
adjacent to some vertex in `X`. -/
@[simp, grind =] lemma mem_closedNeighborhood_iff {G : SimpleGraph V} {X : Set V} {w : V} :
    w ∈ closedNeighborhood G X ↔ w ∈ X ∨ ∃ v ∈ X, G.Adj v w := by
  simp only [closedNeighborhood, Set.mem_iUnion, mem_closedVertexNeighborhood_iff]
  exact ⟨fun ⟨v, hv, h⟩ ↦ h.elim (fun hadj ↦ Or.inr ⟨v, hv, hadj⟩) (fun heq ↦ Or.inl (heq ▸ hv)),
    fun h ↦ h.elim (fun hw ↦ ⟨w, hw, Or.inr rfl⟩) (fun ⟨v, hv, hadj⟩ ↦ ⟨v, hv, Or.inl hadj⟩)⟩
/-- The closed neighborhood of the empty set is empty. -/
@[simp] lemma closedNeighborhood_empty (G : SimpleGraph V) :
    closedNeighborhood G ∅ = ∅ := by ext w; simp

/-- The open neighborhood $N_G(X) = N_G[X] \setminus X$ of a vertex subset `X`. -/
def openNeighborhood (G : SimpleGraph V) (X : Set V) : Set V := closedNeighborhood G X \ X
/-- Definitional expansion of `openNeighborhood`. -/
lemma openNeighborhood_def (G : SimpleGraph V) (X : Set V) :
    openNeighborhood G X = closedNeighborhood G X \ X := rfl
/-- Membership characterization for `openNeighborhood`: `w ∈ N_G(X)` iff `w ∉ X` and `w` has a
neighbor in `X`. -/
@[simp, grind =] lemma mem_openNeighborhood_iff {G : SimpleGraph V} {X : Set V} {w : V} :
    w ∈ openNeighborhood G X ↔ w ∉ X ∧ ∃ v ∈ X, G.Adj v w := by
  rw [openNeighborhood_def, Set.mem_sdiff, mem_closedNeighborhood_iff]; tauto
/-- The open neighborhood `openNeighborhood G X` is disjoint from `X`. -/
lemma disjoint_openNeighborhood_self (G : SimpleGraph V) (X : Set V) :
    Disjoint (openNeighborhood G X) X := disjoint_sdiff_self_left
/-- The open neighborhood of the empty set is empty. -/
@[simp] lemma openNeighborhood_empty (G : SimpleGraph V) :
    openNeighborhood G ∅ = ∅ := by ext w; simp
/-- For a singleton `{v}`, `openNeighborhood G {v}` equals `G.neighborSet v`. -/
@[simp] lemma openNeighborhood_singleton (G : SimpleGraph V) (v : V) :
    openNeighborhood G {v} = G.neighborSet v := by
  ext w
  simp only [mem_openNeighborhood_iff, Set.mem_singleton_iff, exists_eq_left,
    SimpleGraph.mem_neighborSet]
  exact ⟨fun h ↦ h.2, fun hadj ↦ ⟨hadj.ne.symm, hadj⟩⟩
/-- Every open neighborhood `openNeighborhood G X` is contained in `⋃ v ∈ X, G.neighborSet v`. -/
lemma openNeighborhood_subset_biUnion_neighborSet (G : SimpleGraph V) (X : Set V) :
    openNeighborhood G X ⊆ ⋃ v ∈ X, G.neighborSet v :=
  fun _ hw ↦ let ⟨_, v, hv, hadj⟩ := mem_openNeighborhood_iff.mp hw
    Set.mem_iUnion₂.mpr ⟨v, hv, hadj⟩

/-- When `X` is an independent set of `G`, `openNeighborhood G X = ⋃ v ∈ X, G.neighborSet v`. -/
theorem openNeighborhood_eq_biUnion_of_isIndepSet {G : SimpleGraph V} {X : Set V}
    (hX : G.IsIndepSet X) : openNeighborhood G X = ⋃ v ∈ X, G.neighborSet v := by
  refine Set.Subset.antisymm (openNeighborhood_subset_biUnion_neighborSet G X) fun w hw ↦ ?_
  obtain ⟨v, hv, hadj⟩ := Set.mem_iUnion₂.mp hw
  exact mem_openNeighborhood_iff.mpr ⟨fun hwX ↦ hX hv hwX (G.ne_of_adj hadj) hadj, v, hv, hadj⟩

/-- Decomposition of the closed neighborhood as `X ∪ openNeighborhood G X`. -/
lemma closedNeighborhood_eq_union_openNeighborhood (G : SimpleGraph V) (X : Set V) :
    closedNeighborhood G X = X ∪ openNeighborhood G X :=
  (Set.union_sdiff_cancel (fun _ hw ↦ mem_closedNeighborhood_iff.mpr (Or.inl hw))).symm

/-- Monotonicity of induced independence number under subset inclusion. -/
lemma indepNum_induce_mono [Finite V] (G : SimpleGraph V) {X Y : Set V} (h : X ⊆ Y) :
    (G.induce X).indepNum ≤ (G.induce Y).indepNum :=
  SimpleGraph.Embedding.indepNum_le
    { toFun := fun x ↦ ⟨x.1, h x.2⟩
      inj' := fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy)
      map_rel_iff' := Iff.rfl }

/-- The induced independence number of a finite set `X` is at most `X.ncard`. -/
lemma indepNum_induce_le_ncard [Finite V] (G : SimpleGraph V) (X : Set V) :
    (G.induce X).indepNum ≤ X.ncard := by
  rw [← SimpleGraph.cliqueNum_compl, ← Nat.card_coe_set_eq]
  exact (G.induce X)ᶜ.cliqueNum_le_natCard

/-- Subadditivity of induced independence number across a union of two sets. -/
lemma indepNum_induce_union_le [Finite V] (G : SimpleGraph V) (X Y : Set V) :
    (G.induce (X ∪ Y)).indepNum ≤ (G.induce X).indepNum + (G.induce Y).indepNum := by
  classical
  obtain ⟨s, hs⟩ := (G.induce (X ∪ Y)).exists_isNIndepSet_indepNum
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let ιX : X ↪ (X ∪ Y : Set V) := ⟨fun x ↦ ⟨x.1, Or.inl x.2⟩,
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let ιY : Y ↪ (X ∪ Y : Set V) := ⟨fun y ↦ ⟨y.1, Or.inr y.2⟩,
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let sX : Finset X := Finset.univ.filter fun x ↦ ιX x ∈ s
  let sY : Finset Y := Finset.univ.filter fun y ↦ ιY y ∈ s
  have hsX : (G.induce X).IsIndepSet (sX : Set X) := fun _ ha _ hb hne ↦
    hs.isIndepSet (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 (ιX.injective.ne hne)
  have hsY : (G.induce Y).IsIndepSet (sY : Set Y) := fun _ ha _ hb hne ↦
    hs.isIndepSet (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 (ιY.injective.ne hne)
  have hsub : s ⊆ sX.map ιX ∪ sY.map ιY := fun ⟨v, hv⟩ hz ↦
    hv.elim (fun hvX ↦ Finset.mem_union_left _ (Finset.mem_map.mpr
      ⟨⟨v, hvX⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩))
      (fun hvY ↦ Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨⟨v, hvY⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩))
  exact hs.card_eq ▸ (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans
      ((by simp : (sX.map ιX).card + (sY.map ιY).card = sX.card + sY.card).trans_le
        (Nat.add_le_add hsX.card_le_indepNum hsY.card_le_indepNum)))

/-- Exact independence number of a closed vertex neighborhood:
$\alpha(G[N_G[v]]) = \max(1, \alpha(G[N_G(v)]))$. -/
theorem indepNum_induce_closedVertexNeighborhood_eq [Finite V] (G : SimpleGraph V) (v : V) :
    (G.induce (closedVertexNeighborhood G v)).indepNum =
      max 1 (G.induce (G.neighborSet v)).indepNum := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (G.induce (closedVertexNeighborhood G v)).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    let v₀ : closedVertexNeighborhood G v := ⟨v, self_mem_closedVertexNeighborhood G v⟩
    by_cases hv₀ : v₀ ∈ s
    · have hsub : s ⊆ {v₀} := fun u hu ↦ Finset.mem_singleton.mpr <|
        (mem_closedVertexNeighborhood_iff.mp u.2).elim
          (fun hadj ↦ False.elim (hs.isIndepSet hv₀ hu
            (fun h ↦ G.ne_of_adj hadj (congrArg Subtype.val h)) hadj))
          (fun heq ↦ Subtype.ext heq)
      exact (Finset.card_le_card hsub).trans (by simp)
    · let _ : Fintype (G.neighborSet v) := Fintype.ofFinite _
      let ι : G.neighborSet v ↪ closedVertexNeighborhood G v :=
        ⟨fun u ↦ ⟨u.1, neighborSet_subset_closedVertexNeighborhood G v u.2⟩,
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      let s' : Finset (G.neighborSet v) := Finset.univ.filter fun u ↦ ι u ∈ s
      have hs'_ind : (G.induce (G.neighborSet v)).IsIndepSet (s' : Set (G.neighborSet v)) :=
        fun _ ha _ hb hne ↦ hs.isIndepSet (Finset.mem_filter.mp ha).2
          (Finset.mem_filter.mp hb).2 (ι.injective.ne hne)
      have hsub : s ⊆ s'.map ι := fun u hu ↦
        (mem_closedVertexNeighborhood_iff.mp u.2).elim
          (fun hadj ↦ Finset.mem_map.mpr
            ⟨⟨u.1, hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
          (fun heq ↦ False.elim (hv₀ ((Subtype.ext heq : u = v₀) ▸ hu)))
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_map ι).trans_le (hs'_ind.card_le_indepNum.trans (le_max_right _ _)))
  · refine max_le ?_ (indepNum_induce_mono G (neighborSet_subset_closedVertexNeighborhood G v))
    have : Nonempty (closedVertexNeighborhood G v) := ⟨⟨v, self_mem_closedVertexNeighborhood G v⟩⟩
    rw [← SimpleGraph.cliqueNum_compl]
    exact Nat.pos_of_ne_zero (G.induce (closedVertexNeighborhood G v))ᶜ.cliqueNum_ne_zero_of_finite

/-- Upper bound $\alpha(G[N_G[v]]) \le \max(1, \alpha(G[N_G(v)]))$ on the independence number of a
closed vertex neighborhood. -/
theorem indepNum_induce_closedVertexNeighborhood_le [Finite V] (G : SimpleGraph V) (v : V) :
    (G.induce (closedVertexNeighborhood G v)).indepNum ≤
      max 1 (G.induce (G.neighborSet v)).indepNum :=
  (indepNum_induce_closedVertexNeighborhood_eq G v).le

end Neighborhoods

/-! ### 2. König's Identity for Bipartite Graphs -/

section KonigIdentity

/-- **Gallai's vertex-cover–independence identity**: in every finite simple graph `G`,
`G.vertexCoverNum + G.indepNum = Nat.card V`. -/
theorem vertexCoverNum_add_indepNum_eq_natCard {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.vertexCoverNum + (G.indepNum : ℕ∞) = (Nat.card V : ℕ∞) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    have hcov : G.IsVertexCover ((sᶜ : Finset V) : Set V) := by
      rw [Finset.coe_compl, G.isVertexCover_compl]; exact hs.isIndepSet
    have hle : G.vertexCoverNum ≤ (sᶜ.card : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard]; exact hcov.vertexCoverNum_le
    calc G.vertexCoverNum + (G.indepNum : ℕ∞)
        ≤ (sᶜ.card : ℕ∞) + (s.card : ℕ∞) := by rw [← hs.card_eq]; exact add_le_add hle le_rfl
      _ = ((sᶜ.card + s.card : ℕ) : ℕ∞) := (Nat.cast_add _ _).symm
      _ = (Nat.card V : ℕ∞) := by rw [Finset.card_compl_add_card, Nat.card_eq_fintype_card]
  · obtain ⟨c, hc_enc, hc_cov⟩ := G.vertexCoverNum_exists
    let cf : Finset V := c.toFinset
    have hcf_coe : (cf : Set V) = c := Set.coe_toFinset c
    have hind : G.IsIndepSet ((cfᶜ : Finset V) : Set V) := by
      rw [Finset.coe_compl, hcf_coe, G.isIndepSet_compl_iff_isVertexCover]; exact hc_cov
    have hcard_le : Fintype.card V ≤ cf.card + G.indepNum := by
      rw [← Finset.card_add_card_compl cf]
      exact Nat.add_le_add_left hind.card_le_indepNum cf.card
    have hcf_enc : G.vertexCoverNum = (cf.card : ℕ∞) := by
      rw [← hc_enc, ← hcf_coe, Set.encard_coe_eq_coe_finsetCard]
    rw [hcf_enc, ← Nat.cast_add, Nat.card_eq_fintype_card, Nat.cast_le]
    exact hcard_le

/-- **König's matching–independence identity**: in every finite bipartite simple graph `G`,
`G.matchingNumber = Nat.card V - G.indepNum`. -/
theorem matchingNumber_eq_natCard_sub_indepNum_of_isBipartite {V : Type*} [Finite V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) :
    G.matchingNumber = Nat.card V - G.indepNum := by
  have hsum := vertexCoverNum_add_indepNum_eq_natCard G
  rw [← hbip.matchingNumber_eq_vertexCoverNum, ← Nat.cast_add, Nat.cast_inj] at hsum
  omega

end KonigIdentity

/-! ### 3. Touching Induced Matchings, $\alpha(\mathcal{T})$, $\mu(\mathcal{T})$,
  $\mathrm{tree}\text{-}\alpha(G)$, and $\mathrm{tree}\text{-}\mu(G)$ -/

section TreeAlphaAndTreeMu

/-- An edge set `M : Set (Sym2 V)` *touches* a vertex subset `X : Set V` if every edge in `M` has
at least one endpoint in `X`. -/
def Touches {V : Type*} (M : Set (Sym2 V)) (X : Set V) : Prop := ∀ e ∈ M, ∃ v ∈ X, v ∈ e
/-- Definitional expansion of `Touches`. -/
lemma touches_def {V : Type*} (M : Set (Sym2 V)) (X : Set V) :
    Touches M X = ∀ e ∈ M, ∃ v ∈ X, v ∈ e := rfl
/-- Logical characterization of `Touches`. -/
@[grind =] lemma touches_iff {V : Type*} {M : Set (Sym2 V)} {X : Set V} :
    Touches M X ↔ ∀ e ∈ M, ∃ v ∈ X, v ∈ e := Iff.rfl
/-- The empty edge set touches every vertex subset. -/
@[simp] lemma touches_empty {V : Type*} (X : Set V) : Touches ∅ X := fun _ h ↦ False.elim h
/-- A singleton edge set `{e}` touches `X` if and only if `e` has an endpoint in `X`. -/
@[simp, grind =] lemma touches_singleton_iff {V : Type*} {e : Sym2 V} {X : Set V} :
    Touches {e} X ↔ ∃ v ∈ X, v ∈ e :=
  ⟨fun h ↦ h e (Set.mem_singleton e), fun h _ he ↦ (Set.mem_singleton_iff.mp he) ▸ h⟩
/-- Downward monotonicity of `Touches` in the edge set. -/
lemma Touches.mono_left {V : Type*} {M₁ M₂ : Set (Sym2 V)} {X : Set V}
    (h : Touches M₂ X) (hsub : M₁ ⊆ M₂) : Touches M₁ X := fun e he ↦ h e (hsub he)
/-- Upward monotonicity of `Touches` in the vertex subset. -/
lemma Touches.mono_right {V : Type*} {M : Set (Sym2 V)} {X₁ X₂ : Set V}
    (h : Touches M X₁) (hsub : X₁ ⊆ X₂) : Touches M X₂ :=
  fun e he ↦ let ⟨v, hv, hve⟩ := h e he; ⟨v, hsub hv, hve⟩
/-- Pushing an edge set touching `f ⁻¹' X` forward along `f` yields an edge set touching `X`. -/
lemma Touches.image_map_of_preimage {V W : Type*} {M : Set (Sym2 W)} {X : Set V} {f : W → V}
    (h : Touches M (f ⁻¹' X)) : Touches (Sym2.map f '' M) X := by
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨w, hwX, hwe⟩ := h e he
  exact ⟨f w, hwX, Sym2.mem_map.mpr ⟨w, hwe, rfl⟩⟩

private lemma two_mul_ncard_le_natCard_of_isInducedMatching {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : Set (Sym2 V)} (hM : G.IsInducedMatching M) :
    2 * M.ncard ≤ Nat.card V := by
  let φ : M × Bool → V := fun p ↦ if p.2 then p.1.1.out.1 else p.1.1.out.2
  have hmem : ∀ p : M × Bool, φ p ∈ p.1.1 := fun ⟨e, b⟩ ↦ by
    cases b <;> [exact Sym2.out_snd_mem e.1; exact Sym2.out_fst_mem e.1]
  have hadj_out : ∀ e : M, G.Adj e.1.out.1 e.1.out.2 := fun e ↦ by
    change s(e.1.out.1, e.1.out.2) ∈ G.edgeSet
    rw [Sym2.mk_fst_out_snd_out]; exact hM.subset_edgeSet e.2
  have hinj : Function.Injective φ := by
    rintro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ heq
    have he_eq : e₁.1 = e₂.1 := by_contra fun hne ↦
      hM.not_mem_of_ne e₁.2 e₂.2 hne (hmem ⟨e₁, b₁⟩) (heq ▸ hmem ⟨e₂, b₂⟩)
    obtain rfl : e₁ = e₂ := Subtype.ext he_eq
    cases b₁ <;> cases b₂
    · rfl
    · exact False.elim (G.ne_of_adj (hadj_out e₁) heq.symm)
    · exact False.elim (G.ne_of_adj (hadj_out e₁) heq)
    · rfl
  have hle := Nat.card_le_card_of_injective φ hinj
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_bool] at hle
  omega

/-- The maximum cardinality of an induced matching of `G` that touches `X`. -/
noncomputable def touchingMatchingNum {V : Type*} (G : SimpleGraph V) (X : Set V) : ℕ :=
  sSup {k : ℕ | ∃ M : Set (Sym2 V), G.IsInducedMatching M ∧ Touches M X ∧ M.ncard = k}
/-- Definitional expansion of `touchingMatchingNum`. -/
lemma touchingMatchingNum_def {V : Type*} (G : SimpleGraph V) (X : Set V) :
    touchingMatchingNum G X =
      sSup {k : ℕ | ∃ M : Set (Sym2 V), G.IsInducedMatching M ∧ Touches M X ∧ M.ncard = k} := rfl

/-- The set of sizes of induced matchings touching `X` in a finite graph is bounded above. -/
lemma bddAbove_touchingMatchingSet {V : Type*} [Finite V] (G : SimpleGraph V) (X : Set V) :
    BddAbove {k : ℕ | ∃ M : Set (Sym2 V), G.IsInducedMatching M ∧ Touches M X ∧ M.ncard = k} :=
  ⟨G.edgeSet.ncard, fun _ ⟨_, hM, _, hk⟩ ↦ hk ▸ Set.ncard_le_ncard hM.subset_edgeSet
    (Set.toFinite _)⟩

/-- Every finite graph `G` and subset `X` admits an induced matching touching `X` of maximum
cardinality `touchingMatchingNum G X`. -/
theorem exists_isInducedMatching_touches_ncard_eq {V : Type*} [Finite V] (G : SimpleGraph V)
    (X : Set V) :
    ∃ M : Set (Sym2 V), G.IsInducedMatching M ∧ Touches M X ∧ M.ncard = touchingMatchingNum G X :=
  Nat.sSup_mem
    (s := {k : ℕ | ∃ M : Set (Sym2 V), G.IsInducedMatching M ∧ Touches M X ∧ M.ncard = k})
    ⟨0, ∅, G.isInducedMatching_empty, touches_empty X, Set.ncard_empty (Sym2 V)⟩
    (bddAbove_touchingMatchingSet G X)

/-- Any induced matching `M` touching `X` has size at most `touchingMatchingNum G X`. -/
theorem ncard_le_touchingMatchingNum {V : Type*} [Finite V] {G : SimpleGraph V} {X : Set V}
    {M : Set (Sym2 V)} (hM : G.IsInducedMatching M) (ht : Touches M X) :
    M.ncard ≤ touchingMatchingNum G X :=
  le_csSup (bddAbove_touchingMatchingSet G X) ⟨M, hM, ht, rfl⟩

/-- `touchingMatchingNum G X ≤ k` iff every induced matching touching `X` has size at most `k`. -/
@[simp, grind =]
theorem touchingMatchingNum_le_iff {V : Type*} [Finite V] {G : SimpleGraph V} {X : Set V} {k : ℕ} :
    touchingMatchingNum G X ≤ k ↔
      ∀ M : Set (Sym2 V), G.IsInducedMatching M → Touches M X → M.ncard ≤ k :=
  ⟨fun h _ hM ht ↦ (ncard_le_touchingMatchingNum hM ht).trans h,
    fun h ↦ let ⟨M, hM, ht, hcard⟩ := exists_isInducedMatching_touches_ncard_eq G X
      hcard ▸ h M hM ht⟩

/-- No nonempty induced matching touches the empty set: `touchingMatchingNum G ∅ = 0`. -/
@[simp] theorem touchingMatchingNum_empty {V : Type*} [Finite V] (G : SimpleGraph V) :
    touchingMatchingNum G ∅ = 0 := by
  rw [← Nat.le_zero, touchingMatchingNum_le_iff]
  intro M _ ht
  have hMeq : M = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ (ht e he).choose_spec.1
  simp [hMeq]

/-- Monotonicity of `touchingMatchingNum` in the touched vertex set. -/
lemma touchingMatchingNum_mono {V : Type*} [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (h : X ⊆ Y) : touchingMatchingNum G X ≤ touchingMatchingNum G Y :=
  touchingMatchingNum_le_iff.mpr fun _ hM ht ↦ ncard_le_touchingMatchingNum hM (ht.mono_right h)

/-- `touchingMatchingNum G X` is bounded above by `Nat.card V`. -/
lemma touchingMatchingNum_le_natCard {V : Type*} [Finite V] (G : SimpleGraph V) (X : Set V) :
    touchingMatchingNum G X ≤ Nat.card V :=
  touchingMatchingNum_le_iff.mpr fun _ hM _ ↦ by
    have := two_mul_ncard_le_natCard_of_isInducedMatching hM; omega

/-- Pulling back a vertex set along an induced graph embedding cannot increase
`touchingMatchingNum`. -/
lemma touchingMatchingNum_preimage_le_of_embedding {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : H ↪g G) (X : Set V) :
    touchingMatchingNum H (f ⁻¹' X) ≤ touchingMatchingNum G X := by
  rw [touchingMatchingNum_le_iff]
  intro M hM ht
  have hcard : (Sym2.map f '' M).ncard = M.ncard :=
    Set.ncard_image_of_injective M (Sym2.map.injective f.injective)
  exact hcard ▸ ncard_le_touchingMatchingNum (hM.of_embedding f) ht.image_map_of_preimage

/-- The independence number $\alpha(\mathcal{T})$ of an indexed bag family `β : I → Set V`, defined
as $\sup_{x : I} \alpha(G[\beta(x)])$. -/
noncomputable def decompIndepNum {V I : Type*} (G : SimpleGraph V)
    (β : I → Set V) : ℕ := ⨆ x : I, (G.induce (β x)).indepNum
/-- Definitional expansion of `decompIndepNum`. -/
lemma decompIndepNum_def {V I : Type*} (G : SimpleGraph V) (β : I → Set V) :
    decompIndepNum G β = ⨆ x : I, (G.induce (β x)).indepNum := rfl

private lemma bddAbove_range_indepNum_bag {V I : Type*} [Finite V] (G : SimpleGraph V)
    (β : I → Set V) : BddAbove (Set.range fun x : I ↦ (G.induce (β x)).indepNum) :=
  ⟨G.indepNum, by rintro _ ⟨x, rfl⟩; exact (SimpleGraph.Embedding.induce (β x)).indepNum_le⟩

/-- Every bag `β x` has induced independence number at most `decompIndepNum G β`. -/
theorem indepNum_bag_le_decompIndepNum {V I : Type*} [Finite V] (G : SimpleGraph V)
    (β : I → Set V) (x : I) : (G.induce (β x)).indepNum ≤ decompIndepNum G β :=
  le_ciSup (bddAbove_range_indepNum_bag G β) x

/-- `decompIndepNum G β ≤ k` if and only if every bag `β x` has `(G.induce (β x)).indepNum ≤ k`. -/
@[simp, grind =]
theorem decompIndepNum_le_iff {V I : Type*} [Finite V] {G : SimpleGraph V} {β : I → Set V}
    {k : ℕ} : decompIndepNum G β ≤ k ↔ ∀ x : I, (G.induce (β x)).indepNum ≤ k := by
  refine ⟨fun h x ↦ (indepNum_bag_le_decompIndepNum G β x).trans h, fun h ↦ ?_⟩
  by_cases hI : Nonempty I
  · exact ciSup_le h
  · have : IsEmpty I := not_nonempty_iff.mp hI; simp [decompIndepNum]

/-- The induced matching width $\mu(\mathcal{T})$ of an indexed bag family `β : I → Set V`, defined
as $\sup_{x : I} \mathrm{touchingMatchingNum}(G, \beta(x))$. -/
noncomputable def decompMatchingWidth {V I : Type*} (G : SimpleGraph V)
    (β : I → Set V) : ℕ := ⨆ x : I, touchingMatchingNum G (β x)
/-- Definitional expansion of `decompMatchingWidth`. -/
lemma decompMatchingWidth_def {V I : Type*} (G : SimpleGraph V) (β : I → Set V) :
    decompMatchingWidth G β = ⨆ x : I, touchingMatchingNum G (β x) := rfl

private lemma bddAbove_range_touchingMatchingNum_bag {V I : Type*} [Finite V] (G : SimpleGraph V)
    (β : I → Set V) : BddAbove (Set.range fun x : I ↦ touchingMatchingNum G (β x)) :=
  ⟨Nat.card V, by rintro _ ⟨x, rfl⟩; exact touchingMatchingNum_le_natCard G (β x)⟩

/-- Every bag `β x` has touching induced-matching number at most `decompMatchingWidth G β`. -/
theorem touchingMatchingNum_bag_le_decompMatchingWidth {V I : Type*} [Finite V]
    (G : SimpleGraph V) (β : I → Set V) (x : I) :
    touchingMatchingNum G (β x) ≤ decompMatchingWidth G β :=
  le_ciSup (bddAbove_range_touchingMatchingNum_bag G β) x

/-- `decompMatchingWidth G β ≤ μ` iff every bag `β x` has `touchingMatchingNum G (β x) ≤ μ`. -/
@[simp, grind =]
theorem decompMatchingWidth_le_iff {V I : Type*} [Finite V] {G : SimpleGraph V} {β : I → Set V}
    {μ : ℕ} : decompMatchingWidth G β ≤ μ ↔ ∀ x : I, touchingMatchingNum G (β x) ≤ μ := by
  refine ⟨fun h x ↦ (touchingMatchingNum_bag_le_decompMatchingWidth G β x).trans h, fun h ↦ ?_⟩
  by_cases hI : Nonempty I
  · exact ciSup_le h
  · have : IsEmpty I := not_nonempty_iff.mp hI; simp [decompMatchingWidth]

/-- Any induced matching `M` touching some bag `β x` satisfies
`M.ncard ≤ decompMatchingWidth G β`. -/
theorem ncard_le_decompMatchingWidth_of_touches {V I : Type*} [Finite V] {G : SimpleGraph V}
    {β : I → Set V} {M : Set (Sym2 V)} (hM : G.IsInducedMatching M) (x : I)
    (ht : Touches M (β x)) : M.ncard ≤ decompMatchingWidth G β :=
  (ncard_le_touchingMatchingNum hM ht).trans (touchingMatchingNum_bag_le_decompMatchingWidth G β x)

/-- `HasTreeAlphaLe G k` asserts that `G` admits a finite-tree decomposition `(T, β)` with
`decompIndepNum G β ≤ k`. -/
def HasTreeAlphaLe {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (β : Fin n → Set V),
    G.IsTreeDecomposition T β ∧ decompIndepNum G β ≤ k
/-- Definitional expansion of `HasTreeAlphaLe`. -/
lemma hasTreeAlphaLe_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    HasTreeAlphaLe G k = ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (β : Fin n → Set V),
      G.IsTreeDecomposition T β ∧ decompIndepNum G β ≤ k := rfl
/-- Characterization of `HasTreeAlphaLe`. -/
@[simp, grind =] lemma hasTreeAlphaLe_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    HasTreeAlphaLe G k ↔ ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (β : Fin n → Set V),
      G.IsTreeDecomposition T β ∧ decompIndepNum G β ≤ k := Iff.rfl
/-- Parameter monotonicity of `HasTreeAlphaLe`. -/
theorem HasTreeAlphaLe.mono {V : Type*} {G : SimpleGraph V} {k m : ℕ}
    (h : HasTreeAlphaLe G k) (hkm : k ≤ m) : HasTreeAlphaLe G m :=
  let ⟨n, T, β, hTD, hle⟩ := h; ⟨n, T, β, hTD, hle.trans hkm⟩

/-- The *tree-independence number* $\mathrm{tree}\text{-}\alpha(G)$ of a simple graph `G`. -/
noncomputable def treeAlpha {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasTreeAlphaLe G k}
/-- Definitional expansion of `treeAlpha`. -/
lemma treeAlpha_def {V : Type*} (G : SimpleGraph V) :
    treeAlpha G = sInf {k : ℕ | HasTreeAlphaLe G k} := rfl

/-- `HasTreeMuLe G μ` asserts that `G` admits a finite-tree decomposition `(T, β)` with
`decompMatchingWidth G β ≤ μ`. -/
def HasTreeMuLe {V : Type*} (G : SimpleGraph V) (μ : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (β : Fin n → Set V),
    G.IsTreeDecomposition T β ∧ decompMatchingWidth G β ≤ μ
/-- Definitional expansion of `HasTreeMuLe`. -/
lemma hasTreeMuLe_def {V : Type*} (G : SimpleGraph V) (μ : ℕ) :
    HasTreeMuLe G μ = ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (β : Fin n → Set V),
      G.IsTreeDecomposition T β ∧ decompMatchingWidth G β ≤ μ := rfl
/-- Characterization of `HasTreeMuLe`. -/
@[simp, grind =] lemma hasTreeMuLe_iff {V : Type*} {G : SimpleGraph V} {μ : ℕ} :
    HasTreeMuLe G μ ↔ ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (β : Fin n → Set V),
      G.IsTreeDecomposition T β ∧ decompMatchingWidth G β ≤ μ := Iff.rfl
/-- Parameter monotonicity of `HasTreeMuLe`. -/
theorem HasTreeMuLe.mono {V : Type*} {G : SimpleGraph V} {μ₁ μ₂ : ℕ}
    (h : HasTreeMuLe G μ₁) (hle : μ₁ ≤ μ₂) : HasTreeMuLe G μ₂ :=
  let ⟨n, T, β, hTD, hw⟩ := h; ⟨n, T, β, hTD, hw.trans hle⟩

/-- The *induced matching treewidth* $\mathrm{tree}\text{-}\mu(G)$ of a simple graph `G`. -/
noncomputable def treeMu {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {μ : ℕ | HasTreeMuLe G μ}
/-- Definitional expansion of `treeMu`. -/
lemma treeMu_def {V : Type*} (G : SimpleGraph V) :
    treeMu G = sInf {μ : ℕ | HasTreeMuLe G μ} := rfl

/-- Every finite simple graph `G` satisfies `HasTreeAlphaLe G G.indepNum` via its single-bag tree
decomposition. -/
theorem hasTreeAlphaLe_indepNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    HasTreeAlphaLe G G.indepNum :=
  ⟨1, ⊥, fun _ ↦ Set.univ, G.isTreeDecomposition_trivial,
    decompIndepNum_le_iff.mpr fun _ ↦ (SimpleGraph.indepNum_congr G.induceUnivIso).le⟩

/-- Every finite simple graph `G` satisfies `HasTreeMuLe G (Nat.card V)` via its single-bag tree
decomposition. -/
theorem hasTreeMuLe_natCard {V : Type*} [Finite V] (G : SimpleGraph V) :
    HasTreeMuLe G (Nat.card V) :=
  ⟨1, ⊥, fun _ ↦ Set.univ, G.isTreeDecomposition_trivial,
    decompMatchingWidth_le_iff.mpr fun _ ↦ touchingMatchingNum_le_natCard G Set.univ⟩

/-- Attainment of `HasTreeAlphaLe` at `treeAlpha G`. -/
theorem hasTreeAlphaLe_treeAlpha {V : Type*} [Finite V] (G : SimpleGraph V) :
    HasTreeAlphaLe G (treeAlpha G) :=
  Nat.sInf_mem (s := {k : ℕ | HasTreeAlphaLe G k}) ⟨G.indepNum, hasTreeAlphaLe_indepNum G⟩

/-- Attainment of `HasTreeMuLe` at `treeMu G`. -/
theorem hasTreeMuLe_treeMu {V : Type*} [Finite V] (G : SimpleGraph V) :
    HasTreeMuLe G (treeMu G) :=
  Nat.sInf_mem (s := {μ : ℕ | HasTreeMuLe G μ}) ⟨Nat.card V, hasTreeMuLe_natCard G⟩

/-- Characterization `treeAlpha G ≤ k ↔ HasTreeAlphaLe G k`. -/
@[simp, grind =] theorem treeAlpha_le_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    treeAlpha G ≤ k ↔ HasTreeAlphaLe G k :=
  ⟨(hasTreeAlphaLe_treeAlpha G).mono, fun hk ↦ Nat.sInf_le hk⟩

/-- Characterization `treeMu G ≤ μ ↔ HasTreeMuLe G μ`. -/
@[simp, grind =] theorem treeMu_le_iff {V : Type*} [Finite V] {G : SimpleGraph V} {μ : ℕ} :
    treeMu G ≤ μ ↔ HasTreeMuLe G μ :=
  ⟨(hasTreeMuLe_treeMu G).mono, fun hμ ↦ Nat.sInf_le hμ⟩

/-- Every finite simple graph `G` admits a finite-tree decomposition `(T, β)` achieving
`decompIndepNum G β = treeAlpha G`. -/
theorem exists_fin_isTreeDecomposition_treeAlpha {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (β : Fin n → Set V),
      G.IsTreeDecomposition T β ∧ decompIndepNum G β = treeAlpha G := by
  obtain ⟨n, T, β, hTD, hle⟩ := hasTreeAlphaLe_treeAlpha G
  exact ⟨n, T, β, hTD, le_antisymm hle (treeAlpha_le_iff.mpr ⟨n, T, β, hTD, le_rfl⟩)⟩

/-- Every finite simple graph `G` admits a finite-tree decomposition `(T, β)` achieving
`decompMatchingWidth G β = treeMu G`. -/
theorem exists_fin_isTreeDecomposition_treeMu {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (β : Fin n → Set V),
      G.IsTreeDecomposition T β ∧ decompMatchingWidth G β = treeMu G := by
  obtain ⟨n, T, β, hTD, hle⟩ := hasTreeMuLe_treeMu G
  exact ⟨n, T, β, hTD, le_antisymm hle (treeMu_le_iff.mpr ⟨n, T, β, hTD, le_rfl⟩)⟩

private lemma exists_fin_isTreeDecomposition_comp {V I : Type*} [Finite V] {G : SimpleGraph V}
    {T : SimpleGraph I} {β : I → Set V} (hTD : G.IsTreeDecomposition T β) :
    ∃ (n : ℕ) (T' : SimpleGraph (Fin n)) (f : Fin n → I),
      G.IsTreeDecomposition T' (β ∘ f) := by
  classical
  obtain ⟨t₀⟩ := hTD.isTree.connected.nonempty
  let idxType := Unit ⊕ V ⊕ {p : V × V // G.Adj p.1 p.2}
  let idxMap : idxType → I
    | .inl () => t₀
    | .inr (.inl v) => Classical.choose (hTD.exists_mem_of_vertex v)
    | .inr (.inr e) => Classical.choose (hTD.exists_bag_of_adj e.2)
  let A : Set I := Set.range idxMap
  let H : T.Subgraph := T.subtreeHull A
  have hH : H.IsSubtree := hTD.isTree.isSubtree_subtreeHull ⟨t₀, .inl (), rfl⟩
  have hA_sub : A ⊆ H.verts := T.subset_verts_subtreeHull A
  have hTD_H : G.IsTreeDecomposition H.coe (fun s : H.verts ↦ β s.1) := by
    refine hTD.restrict_subtree hH
      (fun v ↦ ⟨idxMap (.inr (.inl v)), hA_sub ⟨.inr (.inl v), rfl⟩,
        Classical.choose_spec (hTD.exists_mem_of_vertex v)⟩)
      (fun u v hadj ↦ ?_)
    have hspec := Classical.choose_spec (hTD.exists_bag_of_adj hadj)
    exact ⟨idxMap (.inr (.inr ⟨(u, v), hadj⟩)), hA_sub ⟨.inr (.inr ⟨(u, v), hadj⟩), rfl⟩,
      hspec.1, hspec.2⟩
  have hH_fin : H.verts.Finite :=
    (hTD.isTree.finite_verts_subtreeHull_iff A).mpr (Set.finite_range idxMap)
  have : Finite H.verts := hH_fin.to_subtype
  let _ : Fintype H.verts := Fintype.ofFinite H.verts
  let e : Fin (Fintype.card H.verts) ≃ H.verts := (Fintype.equivFin H.verts).symm
  exact ⟨Fintype.card H.verts, H.coe.comap e, fun i ↦ (e i).1,
    hTD_H.comap_treeIso { toEquiv := e, map_rel_iff' := Iff.rfl }⟩

/-- Any tree decomposition `(T, β)` of a finite graph `G` over an arbitrary index type `I` with
`decompIndepNum G β ≤ k` witnesses `HasTreeAlphaLe G k`. -/
theorem HasTreeAlphaLe.of_isTreeDecomposition {V I : Type*} [Finite V] {G : SimpleGraph V}
    {T : SimpleGraph I} {β : I → Set V} {k : ℕ} (hTD : G.IsTreeDecomposition T β)
    (hle : decompIndepNum G β ≤ k) : HasTreeAlphaLe G k := by
  obtain ⟨n, T', f, hTD'⟩ := exists_fin_isTreeDecomposition_comp hTD
  exact ⟨n, T', β ∘ f, hTD',
    decompIndepNum_le_iff.mpr fun i ↦ (indepNum_bag_le_decompIndepNum G β (f i)).trans hle⟩

/-- For any tree decomposition `(T, β)` of a finite graph `G` over any index type `I`,
`treeAlpha G ≤ decompIndepNum G β`. -/
theorem treeAlpha_le_decompIndepNum {V I : Type*} [Finite V] {G : SimpleGraph V}
    {T : SimpleGraph I} {β : I → Set V} (hTD : G.IsTreeDecomposition T β) :
    treeAlpha G ≤ decompIndepNum G β :=
  treeAlpha_le_iff.mpr (HasTreeAlphaLe.of_isTreeDecomposition hTD le_rfl)

/-- Any tree decomposition `(T, β)` of a finite graph `G` over an arbitrary index type `I` with
`decompMatchingWidth G β ≤ μ` witnesses `HasTreeMuLe G μ`. -/
theorem HasTreeMuLe.of_isTreeDecomposition {V I : Type*} [Finite V] {G : SimpleGraph V}
    {T : SimpleGraph I} {β : I → Set V} {μ : ℕ} (hTD : G.IsTreeDecomposition T β)
    (hle : decompMatchingWidth G β ≤ μ) : HasTreeMuLe G μ := by
  obtain ⟨n, T', f, hTD'⟩ := exists_fin_isTreeDecomposition_comp hTD
  exact ⟨n, T', β ∘ f, hTD', decompMatchingWidth_le_iff.mpr fun i ↦
    (touchingMatchingNum_bag_le_decompMatchingWidth G β (f i)).trans hle⟩

/-- For any tree decomposition `(T, β)` of a finite graph `G` over any index type `I`,
`treeMu G ≤ decompMatchingWidth G β`. -/
theorem treeMu_le_decompMatchingWidth {V I : Type*} [Finite V] {G : SimpleGraph V}
    {T : SimpleGraph I} {β : I → Set V} (hTD : G.IsTreeDecomposition T β) :
    treeMu G ≤ decompMatchingWidth G β :=
  treeMu_le_iff.mpr (HasTreeMuLe.of_isTreeDecomposition hTD le_rfl)

/-- Monotonicity of `treeAlpha` under induced graph embeddings `H ↪g G`. -/
theorem treeAlpha_le_of_embedding {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : H ↪g G) : treeAlpha H ≤ treeAlpha G := by
  obtain ⟨n, T, β, hTD, hle⟩ := hasTreeAlphaLe_treeAlpha G
  refine (treeAlpha_le_decompIndepNum (hTD.comap_embedding f)).trans
    (decompIndepNum_le_iff.mpr fun i ↦ ?_)
  exact (SimpleGraph.Embedding.indepNum_le
    { toFun := fun w ↦ ⟨f w.1, w.2⟩
      inj' := fun _ _ h ↦ Subtype.ext (f.injective (Subtype.mk.inj h))
      map_rel_iff' := f.map_rel_iff' }).trans
    ((indepNum_bag_le_decompIndepNum G β i).trans hle)

/-- Monotonicity of `treeMu` under induced graph embeddings `H ↪g G`. -/
theorem treeMu_le_of_embedding {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : H ↪g G) : treeMu H ≤ treeMu G := by
  obtain ⟨n, T, β, hTD, hle⟩ := hasTreeMuLe_treeMu G
  exact (treeMu_le_decompMatchingWidth (hTD.comap_embedding f)).trans
    (decompMatchingWidth_le_iff.mpr fun i ↦
      (touchingMatchingNum_preimage_le_of_embedding f (β i)).trans
        ((touchingMatchingNum_bag_le_decompMatchingWidth G β i).trans hle))

/-- Passing to an induced subgraph cannot increase `treeAlpha`. -/
theorem treeAlpha_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) :
    treeAlpha (G.induce S) ≤ treeAlpha G :=
  treeAlpha_le_of_embedding (SimpleGraph.Embedding.induce S)

/-- Passing to an induced subgraph cannot increase `treeMu`. -/
theorem treeMu_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) :
    treeMu (G.induce S) ≤ treeMu G :=
  treeMu_le_of_embedding (SimpleGraph.Embedding.induce S)

/-- Graph isomorphism invariance of `treeAlpha`. -/
theorem treeAlpha_congr {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : treeAlpha G = treeAlpha H :=
  le_antisymm (treeAlpha_le_of_embedding e.toEmbedding)
    (treeAlpha_le_of_embedding e.symm.toEmbedding)

/-- Graph isomorphism invariance of `treeMu`. -/
theorem treeMu_congr {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : treeMu G = treeMu H :=
  le_antisymm (treeMu_le_of_embedding e.toEmbedding)
    (treeMu_le_of_embedding e.symm.toEmbedding)

/-- For every finite simple graph `G`, `treeAlpha G ≤ G.indepNum`. -/
theorem treeAlpha_le_indepNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    treeAlpha G ≤ G.indepNum := treeAlpha_le_iff.mpr (hasTreeAlphaLe_indepNum G)

/-- For every finite simple graph `G`, `treeMu G ≤ Nat.card V`. -/
theorem treeMu_le_natCard {V : Type*} [Finite V] (G : SimpleGraph V) :
    treeMu G ≤ Nat.card V := treeMu_le_iff.mpr (hasTreeMuLe_natCard G)

/-- A finite simple graph `G` satisfies `treeAlpha G = 0` if and only if `V` is empty. -/
theorem treeAlpha_eq_zero_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    treeAlpha G = 0 ↔ IsEmpty V := by
  refine ⟨fun h0 ↦ ⟨fun v ↦ ?_⟩, fun _ ↦ ?_⟩
  · obtain ⟨n, T, β, hTD, hle⟩ := exists_fin_isTreeDecomposition_treeAlpha G
    obtain ⟨i, hvi⟩ := hTD.exists_mem_of_vertex v
    have : Nonempty (β i) := ⟨⟨v, hvi⟩⟩
    have hpos : 0 < (G.induce (β i)).indepNum := by
      rw [← SimpleGraph.cliqueNum_compl]
      exact Nat.pos_of_ne_zero (G.induce (β i))ᶜ.cliqueNum_ne_zero_of_finite
    have hbag := (indepNum_bag_le_decompIndepNum G β i).trans_eq (hle.trans h0)
    omega
  · have hle := treeAlpha_le_indepNum G
    rw [← SimpleGraph.cliqueNum_compl, SimpleGraph.cliqueNum_of_isEmpty] at hle; omega

/-- A finite simple graph `G` satisfies `treeMu G = 0` if and only if `G` is edgeless (`G = ⊥`). -/
theorem treeMu_eq_zero_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    treeMu G = 0 ↔ G = ⊥ := by
  refine ⟨fun h0 ↦ ?_, fun hbot ↦ ?_⟩
  · rw [SimpleGraph.eq_bot_iff_forall_not_adj]
    intro u v hadj
    obtain ⟨n, T, β, hTD, hle⟩ := exists_fin_isTreeDecomposition_treeMu G
    obtain ⟨i, hui, _⟩ := hTD.exists_bag_of_adj hadj
    have hM : G.IsInducedMatching {s(u, v)} := SimpleGraph.isInducedMatching_singleton_iff.mpr hadj
    have ht : Touches {s(u, v)} (β i) := touches_singleton_iff.mpr ⟨u, hui, Sym2.mem_mk_left u v⟩
    have h1 := ncard_le_decompMatchingWidth_of_touches hM i ht
    rw [Set.ncard_singleton, hle, h0] at h1; omega
  · subst hbot
    rw [← Nat.le_zero]
    refine (treeMu_le_decompMatchingWidth
      (SimpleGraph.isTreeDecomposition_trivial (⊥ : SimpleGraph V))).trans ?_
    refine decompMatchingWidth_le_iff.mpr fun _ ↦ touchingMatchingNum_le_iff.mpr fun M hM _ ↦ ?_
    have hMeq : M = ∅ := Set.subset_empty_iff.mp (by simpa using hM.subset_edgeSet)
    simp [hMeq]

private lemma indepNum_induce_le_one_iff_isClique {V : Type*} [Finite V] {G : SimpleGraph V}
    {X : Set V} : (G.induce X).indepNum ≤ 1 ↔ G.IsClique X := by
  classical
  refine ⟨fun hle u hu v hv hne ↦ ?_, fun hcl ↦ ?_⟩
  · by_contra hnadj
    let s : Finset X := {⟨u, hu⟩, ⟨v, hv⟩}
    have hne_sub : (⟨u, hu⟩ : X) ≠ ⟨v, hv⟩ := fun h ↦ hne (congrArg Subtype.val h)
    have hind : (G.induce X).IsIndepSet (s : Set X) := by
      intro a ha b hb hab
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [False.elim (hab rfl), hnadj, fun h ↦ hnadj h.symm, False.elim (hab rfl)]
    have h2 : 2 ≤ (G.induce X).indepNum := by
      simpa [s, Finset.card_pair hne_sub] using hind.card_le_indepNum
    omega
  · obtain ⟨s, hs⟩ := (G.induce X).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    by_contra! hgt
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hgt
    exact hs.isIndepSet ha hb hne (hcl a.2 b.2 (fun h ↦ hne (Subtype.ext h)))

/-- **Chordal characterization of `treeAlpha G ≤ 1`**: a finite simple graph `G` satisfies
`treeAlpha G ≤ 1` if and only if `G` is chordal. -/
theorem treeAlpha_le_one_iff_isChordal {V : Type*} [Finite V] {G : SimpleGraph V} :
    treeAlpha G ≤ 1 ↔ G.IsChordal := by
  refine ⟨fun hle ↦ ?_, fun hch ↦ ?_⟩
  · obtain ⟨n, T, β, hTD, hbags⟩ := treeAlpha_le_iff.mp hle
    exact hTD.isChordal_of_forall_isClique fun i ↦
      indepNum_induce_le_one_iff_isClique.mp (decompIndepNum_le_iff.mp hbags i)
  · obtain ⟨n, T, bag, hJT⟩ := SimpleGraph.isChordal_iff_exists_isJunctionTree.mp hch
    exact treeAlpha_le_iff.mpr ⟨n, T, bag, hJT.isTreeDecomposition,
      decompIndepNum_le_iff.mpr fun i ↦
        indepNum_induce_le_one_iff_isClique.mpr (hJT.bag_isClique i)⟩

/-- On a nonempty finite vertex type `V`, `treeAlpha G = 1` if and only if `G` is chordal. -/
theorem treeAlpha_eq_one_iff_isChordal {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} :
    treeAlpha G = 1 ↔ G.IsChordal := by
  have hne0 : treeAlpha G ≠ 0 := mt treeAlpha_eq_zero_iff.mp (not_isEmpty_of_nonempty V)
  rw [← treeAlpha_le_one_iff_isChordal]; omega

end TreeAlphaAndTreeMu

/-! ### 4. Comparison $\mu(\mathcal{T}) \le \alpha(\mathcal{T})$ and
  $\mathrm{tree}\text{-}\mu(G) \le \mathrm{tree}\text{-}\alpha(G)$ -/

section Comparison

/-- Every induced matching touching `X` contributes one pairwise non-adjacent endpoint in `X` per
edge, so `touchingMatchingNum G X ≤ (G.induce X).indepNum`. -/
theorem touchingMatchingNum_le_indepNum_induce {V : Type*} [Finite V] (G : SimpleGraph V)
    (X : Set V) : touchingMatchingNum G X ≤ (G.induce X).indepNum := by
  classical
  rw [touchingMatchingNum_le_iff]
  intro M hM ht
  let _ : Fintype M := Fintype.ofFinite M
  let _ : Fintype X := Fintype.ofFinite X
  let pick : M → X := fun e ↦
    ⟨Classical.choose (ht e.1 e.2), (Classical.choose_spec (ht e.1 e.2)).1⟩
  have hpick_mem : ∀ e : M, (pick e).1 ∈ e.1 := fun e ↦ (Classical.choose_spec (ht e.1 e.2)).2
  have hpick_inj : Function.Injective pick := fun e₁ e₂ heq ↦ by_contra fun hne ↦
    hM.not_mem_of_ne e₁.2 e₂.2 (fun h ↦ hne (Subtype.ext h))
      (hpick_mem e₁) (congrArg Subtype.val heq ▸ hpick_mem e₂)
  let s : Finset X := Finset.univ.image pick
  have hs_ind : (G.induce X).IsIndepSet (s : Set X) := by
    intro a ha b hb hne
    obtain ⟨e₁, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨e₂, -, rfl⟩ := Finset.mem_image.mp hb
    exact hM.not_adj e₁.2 e₂.2 (fun h ↦ hne (congrArg pick (Subtype.ext h)))
      (hpick_mem e₁) (hpick_mem e₂)
  have hcard : s.card = M.ncard := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact hcard ▸ hs_ind.card_le_indepNum

/-- For every bag family `β : I → Set V` of a finite graph `G`,
`decompMatchingWidth G β ≤ decompIndepNum G β`. -/
theorem decompMatchingWidth_le_decompIndepNum {V I : Type*} [Finite V] (G : SimpleGraph V)
    (β : I → Set V) : decompMatchingWidth G β ≤ decompIndepNum G β :=
  decompMatchingWidth_le_iff.mpr fun x ↦
    (touchingMatchingNum_le_indepNum_induce G (β x)).trans (indepNum_bag_le_decompIndepNum G β x)

/-- For every finite simple graph `G`, `treeMu G ≤ treeAlpha G`. -/
theorem treeMu_le_treeAlpha {V : Type*} [Finite V] (G : SimpleGraph V) :
    treeMu G ≤ treeAlpha G := by
  obtain ⟨n, T, β, hTD, hle⟩ := hasTreeAlphaLe_treeAlpha G
  exact treeMu_le_iff.mpr ⟨n, T, β, hTD, (decompMatchingWidth_le_decompIndepNum G β).trans hle⟩

end Comparison

/-! ### 5. Complete Bipartite Evaluations $\mathrm{tree}\text{-}\alpha(K_{t,t}) = t$ and
  $\mathrm{tree}\text{-}\mu(K_{t,t}) = 1$ -/

section CompleteBipartite

/-- **Helly/median bipartite bag containment lemma**: on a finite vertex type `V`, if every vertex
in `B` is adjacent in `G` to every vertex in `C`, then in any tree decomposition `(T, β)` of `G`
there exists a bag `β x` containing either all of `B` or all of `C`. -/
theorem exists_left_or_right_subset_bag {V I : Type*} [Finite V] {G : SimpleGraph V}
    {T : SimpleGraph I} {β : I → Set V} (hTD : G.IsTreeDecomposition T β)
    {B C : Set V} (hadj : ∀ b ∈ B, ∀ c ∈ C, G.Adj b c) :
    ∃ x : I, B ⊆ β x ∨ C ⊆ β x := by
  classical
  let hT := hTD.isTree
  have hC : C.Finite := Set.toFinite C
  by_cases hpair : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ({x : I | c₁ ∈ β x} ∩ {x : I | c₂ ∈ β x}).Nonempty
  · rcases C.eq_empty_or_nonempty with rfl | _
    · obtain ⟨x₀⟩ := hT.connected.nonempty
      exact ⟨x₀, Or.inr (Set.empty_subset _)⟩
    · obtain ⟨x, hx⟩ := hT.helly_induce_preconnected (s := hC.toFinset)
        (F := fun v ↦ {x : I | v ∈ β x}) (fun v _ ↦ hTD.preconnected_fiber v)
        (fun c₁ hc₁ c₂ hc₂ ↦ hpair c₁ (hC.mem_toFinset.mp hc₁) c₂ (hC.mem_toFinset.mp hc₂))
      exact ⟨x, Or.inr fun c hc ↦ Set.mem_iInter₂.mp hx c (hC.mem_toFinset.mpr hc)⟩
  · push Not at hpair
    obtain ⟨c₁, hc₁, c₂, hc₂, hdisj⟩ := hpair
    have hno_both : ∀ x : I, ¬ (c₁ ∈ β x ∧ c₂ ∈ β x) := fun x hx ↦
      Set.eq_empty_iff_forall_notMem.mp hdisj x hx
    obtain ⟨y₁, hy₁⟩ := hTD.exists_mem_of_vertex c₁
    obtain ⟨y₂, hy₂⟩ := hTD.exists_mem_of_vertex c₂
    obtain ⟨x₁, hx₁, hmin_eq⟩ := Nat.sInf_mem
      (s := {d : ℕ | ∃ x : I, c₁ ∈ β x ∧ T.dist x y₂ = d}) ⟨T.dist y₁ y₂, y₁, hy₁, rfl⟩
    have hmin : ∀ x : I, c₁ ∈ β x → T.dist x₁ y₂ ≤ T.dist x y₂ := fun x hx ↦
      hmin_eq ▸ Nat.sInf_le ⟨x, hx, rfl⟩
    refine ⟨x₁, Or.inl fun b hb ↦ ?_⟩
    obtain ⟨z₁, hbz₁, hc₁z₁⟩ := hTD.exists_bag_of_adj (hadj b hb c₁ hc₁)
    obtain ⟨z₂, hbz₂, hc₂z₂⟩ := hTD.exists_bag_of_adj (hadj b hb c₂ hc₂)
    have hm_c₁ : c₁ ∈ β (hT.median z₁ x₁ y₂) :=
      hTD.mem_bag_of_mem_uniquePath hc₁z₁ hx₁ (hT.median_mem_uniquePath_left z₁ x₁ y₂)
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support
      (hT.median_mem_uniquePath_mid z₁ x₁ y₂)
    have hle := hmin (hT.median z₁ x₁ y₂) hm_c₁
    have hx₁_eq : x₁ = hT.median z₁ x₁ y₂ := hT.connected.dist_eq_zero_iff.mp (by omega)
    have hx₁_path : x₁ ∈ (hT.pathSubgraph z₁ y₂).verts :=
      (hT.mem_verts_pathSubgraph_iff).mpr (hx₁_eq ▸ hT.median_mem_uniquePath_right z₁ x₁ y₂)
    rcases hT.verts_pathSubgraph_subset_union z₁ z₂ y₂ hx₁_path with hzz | hzy
    · exact hTD.mem_bag_of_mem_uniquePath hbz₁ hbz₂ ((hT.mem_verts_pathSubgraph_iff).mp hzz)
    · exact False.elim (hno_both x₁
        ⟨hx₁, hTD.mem_bag_of_mem_uniquePath hc₂z₂ hy₂ ((hT.mem_verts_pathSubgraph_iff).mp hzy)⟩)

/-- Exact tree-independence number of the balanced complete bipartite graph:
$\mathrm{tree}\text{-}\alpha(K_{t,t}) = t$ for all $t \in \mathbb{N}$. -/
@[simp]
theorem treeAlpha_completeBipartiteGraph (t : ℕ) :
    treeAlpha (completeBipartiteGraph (Fin t) (Fin t)) = t := by
  classical
  let K := completeBipartiteGraph (Fin t) (Fin t)
  change treeAlpha K = t
  refine le_antisymm ?_ ?_
  · refine (treeAlpha_le_indepNum K).trans ?_
    obtain ⟨s, hs⟩ := K.exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    by_cases hinl : ∃ i : Fin t, Sum.inl i ∈ s
    · obtain ⟨i₀, hi₀⟩ := hinl
      have hsub : s ⊆ Finset.univ.map Function.Embedding.inl := fun x hx ↦ by
        rcases x with i | j
        · exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
        · exact False.elim (hs.isIndepSet hi₀ hx (by simp) (by simp [K]))
      exact (Finset.card_le_card hsub).trans_eq (by simp)
    · have hsub : s ⊆ Finset.univ.map Function.Embedding.inr := fun x hx ↦ by
        rcases x with i | j
        · exact False.elim (hinl ⟨i, hx⟩)
        · exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
      exact (Finset.card_le_card hsub).trans_eq (by simp)
  · obtain ⟨n, T, β, hTD, hle⟩ := exists_fin_isTreeDecomposition_treeAlpha K
    have hadj : ∀ b ∈ Set.range (Sum.inl : Fin t → Fin t ⊕ Fin t),
        ∀ c ∈ Set.range (Sum.inr : Fin t → Fin t ⊕ Fin t), K.Adj b c := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; simp [K]
    have hind : (⊥ : SimpleGraph (Fin t)).indepNum = t := by
      rw [← SimpleGraph.cliqueNum_compl, compl_bot, SimpleGraph.cliqueNum_top, Nat.card_fin]
    obtain ⟨x, hBx | hCx⟩ := exists_left_or_right_subset_bag hTD hadj
    · let f : (⊥ : SimpleGraph (Fin t)) ↪g K.induce (β x) :=
        { toFun := fun i ↦ ⟨Sum.inl i, hBx ⟨i, rfl⟩⟩
          inj' := fun _ _ h ↦ Sum.inl.inj (Subtype.mk.inj h)
          map_rel_iff' := fun {a b} ↦ by
            change K.Adj (Sum.inl a) (Sum.inl b) ↔ (⊥ : SimpleGraph (Fin t)).Adj a b
            simp [K] }
      calc t = (⊥ : SimpleGraph (Fin t)).indepNum := hind.symm
        _ ≤ (K.induce (β x)).indepNum := f.indepNum_le
        _ ≤ treeAlpha K := (indepNum_bag_le_decompIndepNum K β x).trans_eq hle
    · let f : (⊥ : SimpleGraph (Fin t)) ↪g K.induce (β x) :=
        { toFun := fun j ↦ ⟨Sum.inr j, hCx ⟨j, rfl⟩⟩
          inj' := fun _ _ h ↦ Sum.inr.inj (Subtype.mk.inj h)
          map_rel_iff' := fun {a b} ↦ by
            change K.Adj (Sum.inr a) (Sum.inr b) ↔ (⊥ : SimpleGraph (Fin t)).Adj a b
            simp [K] }
      calc t = (⊥ : SimpleGraph (Fin t)).indepNum := hind.symm
        _ ≤ (K.induce (β x)).indepNum := f.indepNum_le
        _ ≤ treeAlpha K := (indepNum_bag_le_decompIndepNum K β x).trans_eq hle

/-- Exact induced matching treewidth of the balanced complete bipartite graph:
$\mathrm{tree}\text{-}\mu(K_{t,t}) = 1$ for every $t \ge 1$. -/
theorem treeMu_completeBipartiteGraph {t : ℕ} (ht : 1 ≤ t) :
    treeMu (completeBipartiteGraph (Fin t) (Fin t)) = 1 := by
  let K := completeBipartiteGraph (Fin t) (Fin t)
  change treeMu K = 1
  refine le_antisymm ?_ ?_
  · refine (treeMu_le_decompMatchingWidth K.isTreeDecomposition_trivial).trans ?_
    refine decompMatchingWidth_le_iff.mpr fun _ ↦ touchingMatchingNum_le_iff.mpr fun M hM _ ↦ ?_
    by_contra! hgt
    let _ : Fintype M := Fintype.ofFinite M
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.one_lt_card_iff] at hgt
    obtain ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩, hne_sub⟩ := hgt
    have hne : e₁ ≠ e₂ := fun h ↦ hne_sub (Subtype.ext h)
    have hinl : ∃ i : Fin t, Sum.inl i ∈ e₁ := by
      induction e₁ using Sym2.ind with | _ u v =>
      have huv : K.Adj u v := hM.subset_edgeSet he₁
      rcases u with i | i <;> rcases v with j | j
      · simp [K] at huv
      · exact ⟨i, Sym2.mem_mk_left _ _⟩
      · exact ⟨j, Sym2.mem_mk_right _ _⟩
      · simp [K] at huv
    have hinr : ∃ j : Fin t, Sum.inr j ∈ e₂ := by
      induction e₂ using Sym2.ind with | _ u v =>
      have huv : K.Adj u v := hM.subset_edgeSet he₂
      rcases u with i | i <;> rcases v with j | j
      · simp [K] at huv
      · exact ⟨j, Sym2.mem_mk_right _ _⟩
      · exact ⟨i, Sym2.mem_mk_left _ _⟩
      · simp [K] at huv
    obtain ⟨i, hi⟩ := hinl; obtain ⟨j, hj⟩ := hinr
    exact hM.not_adj he₁ he₂ hne hi hj (by simp [K])
  · have hne_bot : K ≠ ⊥ := fun hbot ↦ by
      have hadj : K.Adj (Sum.inl ⟨0, ht⟩) (Sum.inr ⟨0, ht⟩) := by simp [K]
      rw [hbot] at hadj; exact hadj
    exact Nat.one_le_iff_ne_zero.mpr (mt treeMu_eq_zero_iff.mp hne_bot)

end CompleteBipartite

/-! ### 6. Graph-Class Predicates and $t$-Obstructions -/

section GraphClassesAndObstructions

/-- Two finite-graph parameters `p` and `q` are *functionally equivalent* on a graph class `𝒢` if
each parameter is bounded above by a function of the other across all finite graphs in `𝒢`. -/
def AreFunctionallyEquivalentOn (𝒢 : SimpleGraph.GraphClass)
    (p q : ∀ {V : Type} [Finite V], SimpleGraph V → ℕ) : Prop :=
  (∃ f : ℕ → ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G → p G ≤ f (q G)) ∧
    (∃ g : ℕ → ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G → q G ≤ g (p G))
/-- Definitional expansion of `AreFunctionallyEquivalentOn`. -/
lemma areFunctionallyEquivalentOn_def (𝒢 : SimpleGraph.GraphClass)
    (p q : ∀ {V : Type} [Finite V], SimpleGraph V → ℕ) :
    AreFunctionallyEquivalentOn 𝒢 p q =
      ((∃ f : ℕ → ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G → p G ≤ f (q G)) ∧
        (∃ g : ℕ → ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G → q G ≤ g (p G))) := rfl
/-- Logical characterization of `AreFunctionallyEquivalentOn`. -/
@[simp, grind =] lemma areFunctionallyEquivalentOn_iff {𝒢 : SimpleGraph.GraphClass}
    {p q : ∀ {V : Type} [Finite V], SimpleGraph V → ℕ} :
    AreFunctionallyEquivalentOn 𝒢 p q ↔
      (∃ f : ℕ → ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G → p G ≤ f (q G)) ∧
        (∃ g : ℕ → ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G → q G ≤ g (p G)) :=
  Iff.rfl
/-- Symmetry of `AreFunctionallyEquivalentOn`. -/
lemma AreFunctionallyEquivalentOn.symm {𝒢 : SimpleGraph.GraphClass}
    {p q : ∀ {V : Type} [Finite V], SimpleGraph V → ℕ}
    (h : AreFunctionallyEquivalentOn 𝒢 p q) : AreFunctionallyEquivalentOn 𝒢 q p := ⟨h.2, h.1⟩

/-- A graph class `𝒢` has *bounded induced matching treewidth* if there exists `μ : ℕ` bounding
`treeMu G` for all finite graphs `G` in `𝒢`. -/
def HasBoundedTreeMuClass (𝒢 : SimpleGraph.GraphClass) : Prop :=
  ∃ μ : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G → treeMu G ≤ μ
/-- Definitional expansion of `HasBoundedTreeMuClass`. -/
lemma hasBoundedTreeMuClass_def (𝒢 : SimpleGraph.GraphClass) :
    HasBoundedTreeMuClass 𝒢 =
      ∃ μ : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G → treeMu G ≤ μ := rfl
/-- Characterization of `HasBoundedTreeMuClass`. -/
@[simp, grind =] lemma hasBoundedTreeMuClass_iff {𝒢 : SimpleGraph.GraphClass} :
    HasBoundedTreeMuClass 𝒢 ↔
      ∃ μ : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G → treeMu G ≤ μ := Iff.rfl

/-- A graph class `𝒢` has *bounded tree-independence number* if there exists `k : ℕ` bounding
`treeAlpha G` for all finite graphs `G` in `𝒢`. -/
def HasBoundedTreeAlphaClass (𝒢 : SimpleGraph.GraphClass) : Prop :=
  ∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G → treeAlpha G ≤ k
/-- Definitional expansion of `HasBoundedTreeAlphaClass`. -/
lemma hasBoundedTreeAlphaClass_def (𝒢 : SimpleGraph.GraphClass) :
    HasBoundedTreeAlphaClass 𝒢 =
      ∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G → treeAlpha G ≤ k := rfl
/-- Characterization of `HasBoundedTreeAlphaClass`. -/
@[simp, grind =] lemma hasBoundedTreeAlphaClass_iff {𝒢 : SimpleGraph.GraphClass} :
    HasBoundedTreeAlphaClass 𝒢 ↔
      ∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G → treeAlpha G ≤ k := Iff.rfl
/-- Every graph class of bounded `treeAlpha` also has bounded `treeMu`. -/
theorem HasBoundedTreeAlphaClass.hasBoundedTreeMuClass {𝒢 : SimpleGraph.GraphClass}
    (h : HasBoundedTreeAlphaClass 𝒢) : HasBoundedTreeMuClass 𝒢 :=
  let ⟨k, hk⟩ := h; ⟨k, fun _ _ G hG ↦ (treeMu_le_treeAlpha G).trans (hk G hG)⟩

/-- A graph class `𝒢` is *$\chi$-bounded* if there exists `f : ℕ → ℕ` such that every finite graph
`G` in `𝒢` satisfies `G.chromaticNumber ≤ f G.cliqueNum`. -/
def IsChiBoundedClass (𝒢 : SimpleGraph.GraphClass) : Prop :=
  ∃ f : ℕ → ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
    𝒢 G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞)
/-- Definitional expansion of `IsChiBoundedClass`. -/
lemma isChiBoundedClass_def (𝒢 : SimpleGraph.GraphClass) :
    IsChiBoundedClass 𝒢 = ∃ f : ℕ → ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
      𝒢 G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) := rfl
/-- Characterization of `IsChiBoundedClass`. -/
@[simp, grind =] lemma isChiBoundedClass_iff {𝒢 : SimpleGraph.GraphClass} :
    IsChiBoundedClass 𝒢 ↔ ∃ f : ℕ → ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
      𝒢 G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) := Iff.rfl

/-- A graph class `𝒢` is *polynomially $\chi$-bounded* if there exists a polynomial
`P : Polynomial ℕ` such that every finite graph `G` in `𝒢` satisfies
`G.chromaticNumber ≤ P.eval G.cliqueNum`. -/
def IsPolynomiallyChiBoundedClass (𝒢 : SimpleGraph.GraphClass) : Prop :=
  ∃ P : Polynomial ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
    𝒢 G → G.chromaticNumber ≤ ((P.eval G.cliqueNum : ℕ) : ℕ∞)
/-- Definitional expansion of `IsPolynomiallyChiBoundedClass`. -/
lemma isPolynomiallyChiBoundedClass_def (𝒢 : SimpleGraph.GraphClass) :
    IsPolynomiallyChiBoundedClass 𝒢 =
      ∃ P : Polynomial ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
        𝒢 G → G.chromaticNumber ≤ ((P.eval G.cliqueNum : ℕ) : ℕ∞) := rfl
/-- Characterization of `IsPolynomiallyChiBoundedClass`. -/
@[simp, grind =] lemma isPolynomiallyChiBoundedClass_iff {𝒢 : SimpleGraph.GraphClass} :
    IsPolynomiallyChiBoundedClass 𝒢 ↔
      ∃ P : Polynomial ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
        𝒢 G → G.chromaticNumber ≤ ((P.eval G.cliqueNum : ℕ) : ℕ∞) := Iff.rfl
/-- Every polynomially $\chi$-bounded graph class is $\chi$-bounded. -/
theorem IsPolynomiallyChiBoundedClass.isChiBoundedClass {𝒢 : SimpleGraph.GraphClass}
    (h : IsPolynomiallyChiBoundedClass 𝒢) : IsChiBoundedClass 𝒢 :=
  let ⟨P, hP⟩ := h; ⟨fun ω ↦ P.eval ω, hP⟩

/-- Equivalence between `IsPolynomiallyChiBoundedClass` via `Polynomial ℕ` and existence of
monomial constants `C, d : ℕ` bounding `G.chromaticNumber ≤ C * G.cliqueNum ^ d + C`. -/
theorem isPolynomiallyChiBoundedClass_iff_exists_pow_bound {𝒢 : SimpleGraph.GraphClass} :
    IsPolynomiallyChiBoundedClass 𝒢 ↔
      ∃ C d : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
        𝒢 G → G.chromaticNumber ≤ ((C * G.cliqueNum ^ d + C : ℕ) : ℕ∞) := by
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun ⟨C, d, h⟩ ↦ ?_⟩
  · let d : ℕ := P.support.sup id
    let C : ℕ := ∑ e ∈ P.support, P.coeff e
    have heval_le : ∀ x : ℕ, P.eval x ≤ C * x ^ d + C := fun x ↦ by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · exact (Finset.sum_le_sum fun e _ ↦ by cases e <;> simp).trans (Nat.le_add_left C _)
      · have hx1 : ∑ e ∈ P.support, P.coeff e * x ^ e ≤ ∑ e ∈ P.support, P.coeff e * x ^ d :=
          Finset.sum_le_sum fun e he ↦
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (Finset.le_sup (f := id) he))
        rw [← Finset.sum_mul] at hx1
        exact hx1.trans (Nat.le_add_right _ C)
    exact ⟨C, d, fun _ _ G hG ↦ (hP G hG).trans (Nat.cast_le.mpr (heval_le G.cliqueNum))⟩
  · refine ⟨Polynomial.C C * Polynomial.X ^ d + Polynomial.C C, fun _ _ G hG ↦ ?_⟩
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X] using h G hG

/-- A simple graph `G` is a *$t$-obstruction* if `V` is partitioned into four pairwise
disjoint independent sets `A, B, C, D` each of cardinality `t` such that `G.induce (A ∪ B)` and
`G.induce (C ∪ D)` are each isomorphic to the `t`-edge matching
`SimpleGraph.cliqueUnion (fun _ : Fin t ↦ 2)` and every vertex in `B` is adjacent to every vertex
in `C` (with arbitrary edges between `(A, C)`, `(A, D)`, and `(B, D)`). -/
def IsTObstruction {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ A B C D : Set V, A ∪ B ∪ C ∪ D = Set.univ ∧
    Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧
    G.IsIndepSet A ∧ G.IsIndepSet B ∧ G.IsIndepSet C ∧ G.IsIndepSet D ∧
    A.ncard = t ∧ B.ncard = t ∧ C.ncard = t ∧ D.ncard = t ∧
    Nonempty (G.induce (A ∪ B) ≃g SimpleGraph.cliqueUnion (fun _ : Fin t ↦ 2)) ∧
    Nonempty (G.induce (C ∪ D) ≃g SimpleGraph.cliqueUnion (fun _ : Fin t ↦ 2)) ∧
    ∀ b ∈ B, ∀ c ∈ C, G.Adj b c
/-- Definitional expansion of `IsTObstruction`. -/
lemma isTObstruction_def {V : Type*} (G : SimpleGraph V) (t : ℕ) :
    IsTObstruction G t = ∃ A B C D : Set V, A ∪ B ∪ C ∪ D = Set.univ ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧
      G.IsIndepSet A ∧ G.IsIndepSet B ∧ G.IsIndepSet C ∧ G.IsIndepSet D ∧
      A.ncard = t ∧ B.ncard = t ∧ C.ncard = t ∧ D.ncard = t ∧
      Nonempty (G.induce (A ∪ B) ≃g SimpleGraph.cliqueUnion (fun _ : Fin t ↦ 2)) ∧
      Nonempty (G.induce (C ∪ D) ≃g SimpleGraph.cliqueUnion (fun _ : Fin t ↦ 2)) ∧
      ∀ b ∈ B, ∀ c ∈ C, G.Adj b c := rfl
/-- Characterization of `IsTObstruction`. -/
@[simp, grind =] lemma isTObstruction_iff {V : Type*} {G : SimpleGraph V} {t : ℕ} :
    IsTObstruction G t ↔ ∃ A B C D : Set V, A ∪ B ∪ C ∪ D = Set.univ ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧
      G.IsIndepSet A ∧ G.IsIndepSet B ∧ G.IsIndepSet C ∧ G.IsIndepSet D ∧
      A.ncard = t ∧ B.ncard = t ∧ C.ncard = t ∧ D.ncard = t ∧
      Nonempty (G.induce (A ∪ B) ≃g SimpleGraph.cliqueUnion (fun _ : Fin t ↦ 2)) ∧
      Nonempty (G.induce (C ∪ D) ≃g SimpleGraph.cliqueUnion (fun _ : Fin t ↦ 2)) ∧
      ∀ b ∈ B, ∀ c ∈ C, G.Adj b c := Iff.rfl

/-- Every $t$-obstruction contains `completeBipartiteGraph (Fin t) (Fin t)` as an induced
subgraph. -/
theorem completeBipartiteGraph_isIndContained_of_isTObstruction {V : Type*} [Finite V]
    {G : SimpleGraph V} {t : ℕ} (h : IsTObstruction G t) :
    completeBipartiteGraph (Fin t) (Fin t) ⊴ G := by
  classical
  obtain ⟨_, B, C, _, _, _, _, _, hdisjBC, _, _, _, hB_ind, hC_ind, _, _, hB_card, hC_card, _,
    _, _, hadjBC⟩ := h
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Fintype C := Fintype.ofFinite C
  let eB : Fin t ≃ B := (Fintype.equivFinOfCardEq
    (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hB_card])).symm
  let eC : Fin t ≃ C := (Fintype.equivFinOfCardEq
    (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hC_card])).symm
  let f : Fin t ⊕ Fin t → V := Sum.elim (fun i ↦ (eB i).1) (fun j ↦ (eC j).1)
  have hfinj : Function.Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) heq
    · exact congrArg Sum.inl (eB.injective (Subtype.ext heq))
    · dsimp only [f, Sum.elim_inl, Sum.elim_inr] at heq
      exact False.elim (Set.disjoint_left.mp hdisjBC (eB i₁).2 (heq ▸ (eC j₂).2))
    · dsimp only [f, Sum.elim_inl, Sum.elim_inr] at heq
      exact False.elim (Set.disjoint_left.mp hdisjBC (eB i₂).2 (heq.symm ▸ (eC j₁).2))
    · exact congrArg Sum.inr (eC.injective (Subtype.ext heq))
  refine SimpleGraph.Embedding.isIndContained
    { toFun := f, inj' := hfinj, map_rel_iff' := fun {x y} ↦ ?_ }
  dsimp
  rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂ <;> simp only [f, Sum.elim_inl, Sum.elim_inr,
      completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl, Sum.isLeft_inr, Sum.isRight_inr,
      Bool.false_eq_true, and_self, and_false, false_and, or_self, or_false, false_or, iff_false,
      iff_true]
  · by_cases hij : i₁ = i₂
    · subst hij; exact G.loopless.irrefl _
    · exact hB_ind (eB i₁).2 (eB i₂).2 (fun hv ↦ hij (eB.injective (Subtype.ext hv)))
  · exact hadjBC (eB i₁).1 (eB i₁).2 (eC j₂).1 (eC j₂).2
  · exact (hadjBC (eB i₂).1 (eB i₂).2 (eC j₁).1 (eC j₁).2).symm
  · by_cases hij : j₁ = j₂
    · subst hij; exact G.loopless.irrefl _
    · exact hC_ind (eC j₁).2 (eC j₂).2 (fun hv ↦ hij (eC.injective (Subtype.ext hv)))

private lemma isInducedMatching_cliqueUnion_two (t : ℕ) :
    (SimpleGraph.cliqueUnion (fun _ : Fin t ↦ 2)).IsInducedMatching
      (Set.range fun i : Fin t ↦ s((⟨i, 0⟩ : Σ _ : Fin t, Fin 2), ⟨i, 1⟩)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact SimpleGraph.cliqueUnion_adj.mpr ⟨(fun h ↦ by cases h), rfl⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne u hu v hv
    have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
    have hui : u.1 = i := by rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rfl
    have hvj : v.1 = j := by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> rfl
    exact ⟨fun huv ↦ hij (hui ▸ hvj ▸ congrArg Sigma.fst huv),
      fun hadj ↦ hij (hui ▸ hvj ▸ (SimpleGraph.cliqueUnion_adj.mp hadj).2)⟩

private lemma ncard_matching_range_cliqueUnion_two (t : ℕ) :
    (Set.range fun i : Fin t ↦ s((⟨i, 0⟩ : Σ _ : Fin t, Fin 2), ⟨i, 1⟩)).ncard = t := by
  have hinj : Function.Injective
      (fun i : Fin t ↦ s((⟨i, 0⟩ : Σ _ : Fin t, Fin 2), ⟨i, 1⟩)) := fun _ _ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact congrArg Sigma.fst h1
  rw [Set.ncard_range_of_injective hinj, Nat.card_fin]

private lemma le_touchingMatchingNum_of_induce_union_iso_cliqueUnion {V : Type*} [Finite V]
    {G : SimpleGraph V} {X Y Z : Set V} {t : ℕ} (hX : G.IsIndepSet X)
    (hiso : Nonempty (G.induce (X ∪ Y) ≃g SimpleGraph.cliqueUnion (fun _ : Fin t ↦ 2)))
    (hYZ : Y ⊆ Z) : t ≤ touchingMatchingNum G Z := by
  obtain ⟨e⟩ := hiso
  let ι : SimpleGraph.cliqueUnion (fun _ : Fin t ↦ 2) ↪g G :=
    (SimpleGraph.Embedding.induce (X ∪ Y)).comp e.symm.toEmbedding
  let M₀ : Set (Sym2 (Σ _ : Fin t, Fin 2)) :=
    Set.range fun i : Fin t ↦ s((⟨i, 0⟩ : Σ _ : Fin t, Fin 2), ⟨i, 1⟩)
  have hM : G.IsInducedMatching (Sym2.map ι '' M₀) :=
    (isInducedMatching_cliqueUnion_two t).of_embedding ι
  have ht : Touches (Sym2.map ι '' M₀) Z := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    let u := e.symm ⟨i, 0⟩
    let v := e.symm ⟨i, 1⟩
    have hadj : G.Adj u.1 v.1 := e.symm.map_adj_iff.mpr
      (SimpleGraph.cliqueUnion_adj.mpr ⟨(fun h ↦ by cases h), rfl⟩)
    rcases u.2 with huX | huY
    · have hvY : v.1 ∈ Y := v.2.resolve_left fun hvX ↦ hX huX hvX (G.ne_of_adj hadj) hadj
      exact ⟨v.1, hYZ hvY, by simp [ι, v]⟩
    · exact ⟨u.1, hYZ huY, by simp [ι, u]⟩
  have hcard : (Sym2.map ι '' M₀).ncard = t := by
    rw [Set.ncard_image_of_injective _ (Sym2.map.injective ι.injective),
      ncard_matching_range_cliqueUnion_two]
  exact hcard ▸ ncard_le_touchingMatchingNum hM ht

/-- Every $t$-obstruction `G` has induced matching treewidth at least `t` (`t ≤ treeMu G`). -/
theorem le_treeMu_of_isTObstruction {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : IsTObstruction G t) : t ≤ treeMu G := by
  obtain ⟨A, B, C, D, _, _, _, _, _, _, _, hA_ind, _, _, hD_ind, _, _, _, _,
    hisoAB, ⟨eCD⟩, hadjBC⟩ := h
  obtain ⟨n, T, β, hTD, hle⟩ := exists_fin_isTreeDecomposition_treeMu G
  obtain ⟨x, hBx | hCx⟩ := exists_left_or_right_subset_bag hTD hadjBC
  · exact (le_touchingMatchingNum_of_induce_union_iso_cliqueUnion hA_ind hisoAB hBx).trans
      ((touchingMatchingNum_bag_le_decompMatchingWidth G β x).trans_eq hle)
  · let swapDC : G.induce (D ∪ C) ≃g G.induce (C ∪ D) :=
      RelIso.mk ⟨fun v ↦ ⟨v.1, v.2.symm⟩, fun v ↦ ⟨v.1, v.2.symm⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        Iff.rfl
    exact (le_touchingMatchingNum_of_induce_union_iso_cliqueUnion hD_ind
      ⟨swapDC.trans eCD⟩ hCx).trans
      ((touchingMatchingNum_bag_le_decompMatchingWidth G β x).trans_eq hle)

/-- The canonical $t$-obstruction on `Fin 4 × Fin t`, with matchings on parts `(0, 1)` and `(2, 3)`
and a complete bipartite subgraph between parts `1` and `2`. -/
def canonicalTObstruction (t : ℕ) : SimpleGraph (Fin 4 × Fin t) where
  Adj u v :=
    (u.1 = 0 ∧ v.1 = 1 ∧ u.2 = v.2) ∨ (u.1 = 1 ∧ v.1 = 0 ∧ u.2 = v.2) ∨
    (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) ∨
    (u.1 = 2 ∧ v.1 = 3 ∧ u.2 = v.2) ∨ (u.1 = 3 ∧ v.1 = 2 ∧ u.2 = v.2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    exacts [Or.inr (Or.inl ⟨h2, h1, h3.symm⟩), Or.inl ⟨h2, h1, h3.symm⟩,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))), Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1, h3.symm⟩)))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3.symm⟩))))]⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;>
      exact absurd (h1.symm.trans h2) (by decide)⟩

private lemma ncard_part_canonicalTObstruction (t : ℕ) (c : Fin 4) :
    ({u : Fin 4 × Fin t | u.1 = c} : Set (Fin 4 × Fin t)).ncard = t := by
  have hinj : Function.Injective (fun i : Fin t ↦ (c, i)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hrange : Set.range (fun i : Fin t ↦ (c, i)) = {u : Fin 4 × Fin t | u.1 = c} := by
    ext ⟨a, i⟩
    simp only [Set.mem_range, Prod.mk.injEq, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hc, _⟩ ↦ hc.symm, fun ha ↦ ⟨i, ha.symm, rfl⟩⟩
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]

private lemma isIndepSet_part_canonicalTObstruction (t : ℕ) (c : Fin 4) :
    (canonicalTObstruction t).IsIndepSet {u : Fin 4 × Fin t | u.1 = c} := by
  intro _ hu _ hv _ hadj
  simp only [Set.mem_ofPred_eq] at hu hv
  rcases hadj with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;>
    exact absurd ((hu ▸ h1).symm.trans (hv ▸ h2)) (by decide)

/-- For every `t : ℕ`, `canonicalTObstruction t` is a $t$-obstruction. -/
theorem isTObstruction_canonicalTObstruction (t : ℕ) :
    IsTObstruction (canonicalTObstruction t) t := by
  let A : Set (Fin 4 × Fin t) := {u | u.1 = 0}
  let B : Set (Fin 4 × Fin t) := {u | u.1 = 1}
  let C : Set (Fin 4 × Fin t) := {u | u.1 = 2}
  let D : Set (Fin 4 × Fin t) := {u | u.1 = 3}
  have hdisj : ∀ {c₁ c₂ : Fin 4}, c₁ ≠ c₂ →
      Disjoint ({u : Fin 4 × Fin t | u.1 = c₁}) ({u : Fin 4 × Fin t | u.1 = c₂}) :=
    fun hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  refine ⟨A, B, C, D, ?_,
    hdisj (by decide), hdisj (by decide), hdisj (by decide),
    hdisj (by decide), hdisj (by decide), hdisj (by decide),
    isIndepSet_part_canonicalTObstruction t 0, isIndepSet_part_canonicalTObstruction t 1,
    isIndepSet_part_canonicalTObstruction t 2, isIndepSet_part_canonicalTObstruction t 3,
    ncard_part_canonicalTObstruction t 0, ncard_part_canonicalTObstruction t 1,
    ncard_part_canonicalTObstruction t 2, ncard_part_canonicalTObstruction t 3,
    ?_, ?_, fun _ hb _ hc ↦ Or.inr (Or.inr (Or.inl ⟨hb, hc⟩))⟩
  · ext ⟨c, _⟩
    simp only [A, B, C, D, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    fin_cases c <;> simp
  · refine ⟨RelIso.mk
      ⟨fun v ↦ ⟨v.1.2, if v.1.1 = 0 then 0 else 1⟩,
        fun p ↦ if p.2 = 0 then ⟨(0, p.1), Or.inl rfl⟩ else ⟨(1, p.1), Or.inr rfl⟩,
        fun ⟨⟨c, i⟩, h⟩ ↦ by
          change c = 0 ∨ c = 1 at h; rcases h with rfl | rfl <;> rfl,
        fun ⟨i, b⟩ ↦ by fin_cases b <;> rfl⟩
      (fun {u v} ↦ ?_)⟩
    rcases u with ⟨⟨c₁, i₁⟩, h₁⟩; rcases v with ⟨⟨c₂, i₂⟩, h₂⟩
    change c₁ = 0 ∨ c₁ = 1 at h₁; change c₂ = 0 ∨ c₂ = 1 at h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      simp [canonicalTObstruction, SimpleGraph.cliqueUnion_adj, eq_comm]
  · refine ⟨RelIso.mk
      ⟨fun v ↦ ⟨v.1.2, if v.1.1 = 2 then 0 else 1⟩,
        fun p ↦ if p.2 = 0 then ⟨(2, p.1), Or.inl rfl⟩ else ⟨(3, p.1), Or.inr rfl⟩,
        fun ⟨⟨c, i⟩, h⟩ ↦ by
          change c = 2 ∨ c = 3 at h; rcases h with rfl | rfl <;> rfl,
        fun ⟨i, b⟩ ↦ by fin_cases b <;> rfl⟩
      (fun {u v} ↦ ?_)⟩
    rcases u with ⟨⟨c₁, i₁⟩, h₁⟩; rcases v with ⟨⟨c₂, i₂⟩, h₂⟩
    change c₁ = 2 ∨ c₁ = 3 at h₁; change c₂ = 2 ∨ c₂ = 3 at h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      simp [canonicalTObstruction, SimpleGraph.cliqueUnion_adj, eq_comm]

/-- Exact induced matching treewidth of the canonical $t$-obstruction:
$\mathrm{tree}\text{-}\mu(\mathrm{canonicalTObstruction}(t)) = t$ for all $t \in \mathbb{N}$. -/
@[simp]
theorem treeMu_canonicalTObstruction (t : ℕ) :
    treeMu (canonicalTObstruction t) = t := by
  refine le_antisymm ?_ (le_treeMu_of_isTObstruction (isTObstruction_canonicalTObstruction t))
  refine (treeMu_le_decompMatchingWidth (canonicalTObstruction t).isTreeDecomposition_trivial).trans
    (decompMatchingWidth_le_iff.mpr fun _ ↦ touchingMatchingNum_le_iff.mpr fun M hM _ ↦ ?_)
  let meetsB : Sym2 (Fin 4 × Fin t) → Prop := fun e ↦ ∃ i : Fin t, (1, i) ∈ e
  let meetsC : Sym2 (Fin 4 × Fin t) → Prop := fun e ↦ ∃ j : Fin t, (2, j) ∈ e
  have hedge : ∀ e ∈ M, (∃ i : Fin t, e = s((0, i), (1, i))) ∨
      (∃ i j : Fin t, e = s((1, i), (2, j))) ∨ (∃ j : Fin t, e = s((2, j), (3, j))) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rcases u with ⟨c₁, i₁⟩; rcases v with ⟨c₂, i₂⟩
    have huv : (canonicalTObstruction t).Adj (c₁, i₁) (c₂, i₂) := hM.subset_edgeSet he
    rcases huv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨i₁, rfl⟩
    · exact Or.inl ⟨i₁, Sym2.eq_swap⟩
    · exact Or.inr (Or.inl ⟨i₁, i₂, rfl⟩)
    · exact Or.inr (Or.inl ⟨i₂, i₁, Sym2.eq_swap⟩)
    · exact Or.inr (Or.inr ⟨i₁, rfl⟩)
    · exact Or.inr (Or.inr ⟨i₁, Sym2.eq_swap⟩)
  have hno_cross : ∀ {e₁ e₂}, e₁ ∈ M → e₂ ∈ M → e₁ ≠ e₂ → ¬ (meetsB e₁ ∧ meetsC e₂) := by
    rintro e₁ e₂ he₁ he₂ hne ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact hM.not_adj he₁ he₂ hne hi hj (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  by_cases hmid : ∃ e ∈ M, ∃ i j : Fin t, e = s((1, i), (2, j))
  · obtain ⟨e₀, he₀, i₀, j₀, rfl⟩ := hmid
    have hMsub : M ⊆ {s((1, i₀), (2, j₀))} := fun e he ↦ by
      rw [Set.mem_singleton_iff]
      by_contra hne
      rcases hedge e he with ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨j, rfl⟩
      · exact hno_cross he he₀ hne ⟨⟨i, Sym2.mem_mk_right _ _⟩, ⟨j₀, Sym2.mem_mk_right _ _⟩⟩
      · exact hno_cross he he₀ hne ⟨⟨i, Sym2.mem_mk_left _ _⟩, ⟨j₀, Sym2.mem_mk_right _ _⟩⟩
      · exact hno_cross he₀ he (Ne.symm hne)
          ⟨⟨i₀, Sym2.mem_mk_left _ _⟩, ⟨j, Sym2.mem_mk_left _ _⟩⟩
    have ht1 : 1 ≤ t := by have := i₀.2; omega
    exact (Set.ncard_le_ncard hMsub (Set.toFinite _)).trans (by simp [ht1])
  · by_cases hleft : ∃ e ∈ M, ∃ i : Fin t, e = s((0, i), (1, i))
    · obtain ⟨e₀, he₀, i₀, rfl⟩ := hleft
      have hsub : M ⊆ (fun i : Fin t ↦ s(((0 : Fin 4), i), (1, i))) '' Set.univ := fun e he ↦ by
        rcases hedge e he with ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨i, Set.mem_univ i, rfl⟩
        · exact False.elim (hmid ⟨_, he, i, j, rfl⟩)
        · have hne : s(((0 : Fin 4), i₀), (1, i₀)) ≠ s((2, j), (3, j)) := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
          exact False.elim (hno_cross he₀ he hne
            ⟨⟨i₀, Sym2.mem_mk_right _ _⟩, ⟨j, Sym2.mem_mk_left _ _⟩⟩)
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_image_le (Set.toFinite _)).trans_eq (by simp))
    · have hsub : M ⊆ (fun j : Fin t ↦ s(((2 : Fin 4), j), (3, j))) '' Set.univ := fun e he ↦ by
        rcases hedge e he with ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨j, rfl⟩
        · exact False.elim (hleft ⟨_, he, i, rfl⟩)
        · exact False.elim (hmid ⟨_, he, i, j, rfl⟩)
        · exact ⟨j, Set.mem_univ j, rfl⟩
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_image_le (Set.toFinite _)).trans_eq (by simp))

end GraphClassesAndObstructions

end Papers.arxiv_2405_04617
