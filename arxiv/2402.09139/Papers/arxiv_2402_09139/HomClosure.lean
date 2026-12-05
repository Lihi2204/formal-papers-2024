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

public import Mathlib.Data.List.TFAE
public import PaperLib.Combinatorics.GraphMinor.CopRobberPillar
public import Papers.arxiv_2402_09139.ExactnessDepth

import Mathlib.Tactic.TFAE

/-!
# Game–Treewidth Equivalences and Homomorphism-Distinguishing Closure

Formalizes general-graph tree decompositions and bag-fiber connectivity, the full biconditional
characterization of monotone and non-monotone $q$-placement $k$-cops-and-robber games by
bounded-depth treewidth, the seven-way equivalence theorem concluding Section 5, and the
homomorphism-distinguishing closure theorems of Section 6 from `arXiv:2402.09139v1`.

## Main declarations

* `Papers.«arxiv-2402.09139».IsGraphTreeDecomposition`,
  `Papers.«arxiv-2402.09139».IsGraphTreeDecompositionOfDepthLe`,
  `Papers.«arxiv-2402.09139».HasGraphBoundedDepthTreewidth`,
  `Papers.«arxiv-2402.09139».hasBoundedDepthTreewidth_iff_loopClosure`: tree decompositions on
  general graphs `Graph V β` and equivalence between $G$ and $G^\circ$.
* `Papers.«arxiv-2402.09139».IsGraphTreeDecomposition.connected_bagFiber`,
  `Papers.«arxiv-2402.09139».isTreeDecomposition_connected_bagFiber`: connectivity of the induced
  subtree of bags intersecting a connected vertex subset.
* `Papers.«arxiv-2402.09139».isMonVertexPlacementCopWin_iff_hasBoundedDepthTreewidth`,
  `Papers.«arxiv-2402.09139».isMonEdgeCopWin_loopClosure_iff_hasBoundedDepthTreewidth`,
  `Papers.«arxiv-2402.09139».isMonEdgeCopWin_ofSimpleGraph_iff_hasBoundedDepthTreewidth`: full
  biconditional game characterizations of $\mathcal{T}^k_q$.
* `Papers.«arxiv-2402.09139».isVertexPlacementCopWin_iff_isMonVertexPlacementCopWin`,
  `Papers.«arxiv-2402.09139».isEdgeCopWin_loopClosure_iff_isMonEdgeCopWin`,
  `Papers.«arxiv-2402.09139».isEdgeCopWin_ofSimpleGraph_iff_isMonEdgeCopWin`: monotonicity of the
  $q$-placement $k$-cops-and-robber games across all $k, q \in \mathbb{N}$.
* `Papers.«arxiv-2402.09139».boundedDepthTreewidth_cops_tfae`: seven-way equivalence for
  $k, q \ge 1$.
* `Papers.«arxiv-2402.09139».isHomDistinguishingClosed_isEdgeCopWin_ofSimpleGraph`,
  `Papers.«arxiv-2402.09139».isHomDistinguishingClosed_hasBoundedDepthTreewidth`:
  homomorphism-distinguishing closure of $\mathrm{CR}^k_q$ ($k, q \ge 1$) and of $\mathcal{T}^k_q$
  ($k, q \ge 0$).

## Source correspondence

* `\label{def:tree_decomp}` (L225–238) — `IsGraphTreeDecomposition`,
  `IsGraphTreeDecompositionOfDepthLe`, `HasGraphBoundedDepthTreewidth`.
* `\label{lem:tdec-conn}` (L241–246) — `IsGraphTreeDecomposition.connected_bagFiber`,
  `isTreeDecomposition_connected_bagFiber`.
* `\label{lem:moncr-vs-tkq}` (L473–477) — `isMonVertexPlacementCopWin_iff_hasBoundedDepthTreewidth`,
  `isMonEdgeCopWin_loopClosure_iff_hasBoundedDepthTreewidth`,
  `isMonEdgeCopWin_ofSimpleGraph_iff_hasBoundedDepthTreewidth`.
* `\label{thm:equivalence}` (L820–832) — `boundedDepthTreewidth_cops_tfae`.
* `\label{sec:hom}`, `\label{lem:cop-hdc}` (L868–872) —
  `isHomDistinguishingClosed_isEdgeCopWin_ofSimpleGraph`,
  `isHomDistinguishingClosed_isMonEdgeCopWin_ofSimpleGraph`.
* `\label{sec:hom}`, Main Theorem (L876–889) —
  `isHomDistinguishingClosed_hasBoundedDepthTreewidth`,
  `isHomDistinguishingClosed_isMonVertexPlacementCopWin`.

## Formalization notes

* `\label{lem:moncr-vs-tkq}` (`exactness-tree-dec-arxiv.tex:475`) states the equivalence on $G$ for
  all $k, q \in \mathbb{N}$; on `Graph.ofSimpleGraph G` it requires $1 \le k$ and $1 \le q$
  (counterexamples `isMonEdgeCopWin_ofSimpleGraph_bot_fin1_zero_left` and
  `isMonEdgeCopWin_ofSimpleGraph_bot_fin1_zero_right` in `PreTreeDecompEquiv.lean`), while holding
  for all $k, q \in \mathbb{N}$ on `loopClosure G` and in the vertex-robber game.
-/

public section

namespace Papers.arxiv_2402_09139

open Set SimpleGraph
open scoped Graph Sym2

/-! ### 1. General-Graph Tree Decompositions and Bag-Fiber Connectivity -/

/-- Tree decomposition `(T, X)` of a general graph `H : Graph V β` allowing loops and parallel
edges: the bags cover $V(H)$, every link of $H$ has both endpoints in a common bag, and every
vertex fiber induces a preconnected subgraph of $T$. -/
def IsGraphTreeDecomposition {V β I : Type*} (H : Graph V β) (T : SimpleGraph I)
    (X : I → Set V) : Prop :=
  T.IsTree ∧ (⋃ t : I, X t) = V(H) ∧
    (∀ ⦃e : β⦄ ⦃u v : V⦄, H.IsLink e u v → ∃ t : I, u ∈ X t ∧ v ∈ X t) ∧
    (∀ v ∈ V(H), (T.induce {t : I | v ∈ X t}).Preconnected)

theorem isGraphTreeDecomposition_def {V β I : Type*} (H : Graph V β) (T : SimpleGraph I)
    (X : I → Set V) :
    IsGraphTreeDecomposition H T X =
      (T.IsTree ∧ (⋃ t : I, X t) = V(H) ∧
        (∀ ⦃e : β⦄ ⦃u v : V⦄, H.IsLink e u v → ∃ t : I, u ∈ X t ∧ v ∈ X t) ∧
        (∀ v ∈ V(H), (T.induce {t : I | v ∈ X t}).Preconnected)) := by rfl

@[simp, grind =]
theorem isGraphTreeDecomposition_iff {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {X : I → Set V} :
    IsGraphTreeDecomposition H T X ↔
      T.IsTree ∧ (⋃ t : I, X t) = V(H) ∧
        (∀ ⦃e : β⦄ ⦃u v : V⦄, H.IsLink e u v → ∃ t : I, u ∈ X t ∧ v ∈ X t) ∧
        (∀ v ∈ V(H), (T.induce {t : I | v ∈ X t}).Preconnected) := by rfl

/-- Bounded-depth tree decomposition `(T, r, X)` of `H : Graph V β` with bag sizes at most `k`
(width at most `k - 1`) and root-to-node bag-union sizes at most `q`. -/
def IsGraphTreeDecompositionOfDepthLe {V β I : Type*} (H : Graph V β) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (X : I → Set V) (k q : ℕ) : Prop :=
  IsGraphTreeDecomposition H T X ∧ (∀ t : I, (X t).Finite ∧ (X t).ncard ≤ k) ∧
    (∀ t : I, (⋃ s ∈ {s : I | hT.IsAncestor r s t}, X s).ncard ≤ q)

theorem isGraphTreeDecompositionOfDepthLe_def {V β I : Type*} (H : Graph V β) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (X : I → Set V) (k q : ℕ) :
    IsGraphTreeDecompositionOfDepthLe H hT r X k q =
      (IsGraphTreeDecomposition H T X ∧ (∀ t : I, (X t).Finite ∧ (X t).ncard ≤ k) ∧
        (∀ t : I, (⋃ s ∈ {s : I | hT.IsAncestor r s t}, X s).ncard ≤ q)) := by rfl

@[simp, grind =]
theorem isGraphTreeDecompositionOfDepthLe_iff {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {X : I → Set V} {k q : ℕ} :
    IsGraphTreeDecompositionOfDepthLe H hT r X k q ↔
      IsGraphTreeDecomposition H T X ∧ (∀ t : I, (X t).Finite ∧ (X t).ncard ≤ k) ∧
        (∀ t : I, (⋃ s ∈ {s : I | hT.IsAncestor r s t}, X s).ncard ≤ q) := by rfl

/-- `H : Graph V β` admits a finite rooted tree decomposition with bag sizes at most `k` (width at
most `k - 1`) and depth at most `q`. -/
def HasGraphBoundedDepthTreewidth {V β : Type*} (H : Graph V β) (k q : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n) (X : Fin n → Set V),
    IsGraphTreeDecompositionOfDepthLe H hT r X k q

theorem hasGraphBoundedDepthTreewidth_def {V β : Type*} (H : Graph V β) (k q : ℕ) :
    HasGraphBoundedDepthTreewidth H k q =
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n) (X : Fin n → Set V),
        IsGraphTreeDecompositionOfDepthLe H hT r X k q := by rfl

@[simp, grind =]
theorem hasGraphBoundedDepthTreewidth_iff {V β : Type*} {H : Graph V β} {k q : ℕ} :
    HasGraphBoundedDepthTreewidth H k q ↔
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n) (X : Fin n → Set V),
        IsGraphTreeDecompositionOfDepthLe H hT r X k q := by rfl

/-- Every tree decomposition of `G` is a tree decomposition of `loopClosure G` and vice versa. -/
theorem isTreeDecomposition_iff_loopClosure {V I : Type*} (G : SimpleGraph V) (T : SimpleGraph I)
    (X : I → Set V) :
    G.IsTreeDecomposition T X ↔
      IsGraphTreeDecomposition (SimpleGraph.PlacementCopRobber.loopClosure G) T X := by
  rw [SimpleGraph.isTreeDecomposition_iff, isGraphTreeDecomposition_iff, vertexSet_loopClosure]
  refine ⟨fun ⟨hT, hU, hadj, hfib⟩ ↦ ⟨hT, hU, ?_, fun v _ ↦ hfib v⟩,
    fun ⟨hT, hU, hlink, hfib⟩ ↦ ⟨hT, hU, ?_, fun v ↦ hfib v (mem_univ v)⟩⟩
  · intro e u v hl
    rcases (loopClosure_isLink_iff.mp hl).2 with rfl | huv
    · obtain ⟨t, ht⟩ := mem_iUnion.mp (hU.symm ▸ mem_univ u)
      exact ⟨t, ht, ht⟩
    · exact hadj huv
  · intro u v huv
    exact hlink (loopClosure_isLink_iff.mpr ⟨rfl, Or.inr huv⟩)

/-- Equivalence of `(k, q)`-bounded-depth tree decompositions between `G` and `loopClosure G`. -/
theorem isTreeDecompositionOfDepthLe_iff_loopClosure {V I : Type*} (G : SimpleGraph V)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) (X : I → Set V) (k q : ℕ) :
    G.IsTreeDecompositionOfDepthLe hT r X k q ↔
      IsGraphTreeDecompositionOfDepthLe (SimpleGraph.PlacementCopRobber.loopClosure G)
        hT r X k q := by
  simp only [SimpleGraph.isTreeDecompositionOfDepthLe_iff, isGraphTreeDecompositionOfDepthLe_iff,
    isTreeDecomposition_iff_loopClosure]

/-- Equivalence of `(k, q)`-bounded-depth treewidth between `G` and `loopClosure G` for all
`k, q : ℕ`. -/
theorem hasBoundedDepthTreewidth_iff_loopClosure {V : Type*} (G : SimpleGraph V) (k q : ℕ) :
    G.HasBoundedDepthTreewidth k q ↔
      HasGraphBoundedDepthTreewidth (SimpleGraph.PlacementCopRobber.loopClosure G) k q := by
  simp only [SimpleGraph.hasBoundedDepthTreewidth_iff, hasGraphBoundedDepthTreewidth_iff,
    isTreeDecompositionOfDepthLe_iff_loopClosure]

/-- If $U \subseteq V(H)$ is nonempty and walk-connected inside $H$, and $(T, X)$ is a tree
decomposition of $H$, then $T[\{t \in V(T) \mid (U \cap X_t).\mathrm{Nonempty}\}]$ is connected. -/
theorem IsGraphTreeDecomposition.connected_bagFiber {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {X : I → Set V} (h : IsGraphTreeDecomposition H T X) {U : Set V}
    (hU_ne : U.Nonempty) (hUV : U ⊆ V(H))
    (hU_walk : ∀ ⦃u v : V⦄, u ∈ U → v ∈ U → ∃ p : H.Walk u v, ∀ w ∈ p.support, w ∈ U) :
    (T.induce {t : I | (U ∩ X t).Nonempty}).Connected := by
  obtain ⟨_, hcov, hlink, hfib⟩ := isGraphTreeDecomposition_iff.mp h
  have hlift : ∀ {v : V} {t₁ t₂ : I} (hv : v ∈ U) (ht₁ : v ∈ X t₁) (ht₂ : v ∈ X t₂),
      (T.induce {t : I | (U ∩ X t).Nonempty}).Reachable
        ⟨t₁, ⟨v, hv, ht₁⟩⟩ ⟨t₂, ⟨v, hv, ht₂⟩⟩ := by
    intro v t₁ t₂ hv ht₁ ht₂
    obtain ⟨q⟩ := hfib v (hUV hv) ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    let ι : T.induce {t : I | v ∈ X t} →g T.induce {t : I | (U ∩ X t).Nonempty} :=
      { toFun := fun s ↦ ⟨s.1, ⟨v, hv, s.2⟩⟩, map_rel' := fun hadj ↦ hadj }
    exact ⟨q.map ι⟩
  have hwalk : ∀ {u₁ u₂ : V} (p : H.Walk u₁ u₂), (∀ w ∈ p.support, w ∈ U) →
      ∀ {t₁ t₂ : I} (hu₁ : u₁ ∈ U) (ht₁ : u₁ ∈ X t₁) (hu₂ : u₂ ∈ U) (ht₂ : u₂ ∈ X t₂),
        (T.induce {t : I | (U ∩ X t).Nonempty}).Reachable
          ⟨t₁, ⟨u₁, hu₁, ht₁⟩⟩ ⟨t₂, ⟨u₂, hu₂, ht₂⟩⟩ := by
    intro u₁ u₂ p hp
    induction p with
    | nil => intro t₁ t₂ hu₁ ht₁ _ ht₂; exact hlift hu₁ ht₁ ht₂
    | @cons a b c _ hl q ih =>
      intro t₁ t₂ ha ht₁ hc ht₂
      have hb : b ∈ U := hp b (by
        rw [Graph.Walk.support_cons]; exact List.mem_cons_of_mem a q.start_mem_support)
      obtain ⟨t_ab, hta, htb⟩ := hlink hl
      exact (hlift ha ht₁ hta).trans
        (ih (fun w hw ↦ hp w (by
          rw [Graph.Walk.support_cons]; exact List.mem_cons_of_mem a hw)) hb htb hc ht₂)
  obtain ⟨u₀, hu₀⟩ := hU_ne
  obtain ⟨t₀, ht₀⟩ := mem_iUnion.mp (hcov.symm ▸ hUV hu₀)
  refine (SimpleGraph.connected_iff _).mpr ⟨fun ⟨t₁, ⟨u₁, hu₁, ht₁⟩⟩ ⟨t₂, ⟨u₂, hu₂, ht₂⟩⟩ ↦ ?_,
    ⟨⟨t₀, ⟨u₀, hu₀, ht₀⟩⟩⟩⟩
  obtain ⟨p, hp⟩ := hU_walk hu₁ hu₂
  exact hwalk p hp hu₁ ht₁ hu₂ ht₂

/-- If `(G.induce U).Connected` and `(T, X)` is a tree decomposition of `G`, then the induced
subtree `T.induce {t | (U ∩ X t).Nonempty}` of bags intersecting `U` is connected. -/
theorem isTreeDecomposition_connected_bagFiber {V I : Type*} {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) {U : Set V}
    (hU : (G.induce U).Connected) :
    (T.induce {t : I | (U ∩ X t).Nonempty}).Connected := by
  obtain ⟨⟨u₀, hu₀⟩⟩ := hU.nonempty
  refine ((isTreeDecomposition_iff_loopClosure G T X).mp hTD).connected_bagFiber ⟨u₀, hu₀⟩
    ((vertexSet_loopClosure G).symm ▸ subset_univ U) fun u v hu hv ↦ ?_
  obtain ⟨q⟩ := hU.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  let ι : G.induce U →g G := { toFun := Subtype.val, map_rel' := fun hadj ↦ hadj }
  refine ⟨(q.map ι).toGraph.mapLe (ofSimpleGraph_le_loopClosure G), fun w hw ↦ ?_⟩
  have hw' : w ∈ (q.map ι).support := by simpa using hw
  rw [Walk.support_map, List.mem_map] at hw'
  obtain ⟨z, _, rfl⟩ := hw'
  exact z.2

/-! ### 2. Full Game Biconditionals, Monotonicity, and Seven-Way Equivalence -/

/-- Full biconditional between monotone `(k, q)`-cop-win in the vertex-robber game and
`(k, q)`-bounded-depth treewidth for all `k, q : ℕ` on finite simple graphs. -/
theorem isMonVertexPlacementCopWin_iff_hasBoundedDepthTreewidth {V : Type*} [Finite V]
    (G : SimpleGraph V) (k q : ℕ) :
    G.IsMonVertexPlacementCopWin k q ↔ G.HasBoundedDepthTreewidth k q :=
  SimpleGraph.isMonVertexPlacementCopWin_iff_hasBoundedDepthTreewidth G k q

/-- Characterization of non-monotone vertex-robber `(k, q)`-cop-win via bounded-depth treewidth for
all `k, q : ℕ` on finite simple graphs. -/
theorem isVertexPlacementCopWin_iff_hasBoundedDepthTreewidth {V : Type*} [Finite V]
    (G : SimpleGraph V) (k q : ℕ) :
    G.IsVertexPlacementCopWin k q ↔ G.HasBoundedDepthTreewidth k q :=
  SimpleGraph.isVertexPlacementCopWin_iff_hasBoundedDepthTreewidth G k q

/-- Monotonicity of the vertex-robber $q$-placement $k$-cops-and-robber game on finite simple
graphs across all `k, q : ℕ`. -/
theorem isVertexPlacementCopWin_iff_isMonVertexPlacementCopWin {V : Type*} [Finite V]
    (G : SimpleGraph V) (k q : ℕ) :
    G.IsVertexPlacementCopWin k q ↔ G.IsMonVertexPlacementCopWin k q :=
  SimpleGraph.isVertexPlacementCopWin_iff_isMonVertexPlacementCopWin G k q

/-- Full biconditional between $\mathrm{mon\text{-}CR}^k_q(G^\circ)$ and `(k, q)`-bounded-depth
treewidth for all `k, q : ℕ` on finite simple graphs. -/
theorem isMonEdgeCopWin_loopClosure_iff_hasBoundedDepthTreewidth {V : Type*} [Finite V]
    (G : SimpleGraph V) (k q : ℕ) :
    SimpleGraph.PlacementCopRobber.IsMonEdgeCopWin
      (SimpleGraph.PlacementCopRobber.loopClosure G) k q ↔ G.HasBoundedDepthTreewidth k q :=
  SimpleGraph.PlacementCopRobber.isMonEdgeCopWin_loopClosure_iff_hasBoundedDepthTreewidth G k q

/-- Characterization of $\mathrm{CR}^k_q(G^\circ)$ via bounded-depth treewidth for all
`k, q : ℕ` on finite simple graphs. -/
theorem isEdgeCopWin_loopClosure_iff_hasBoundedDepthTreewidth {V : Type*} [Finite V]
    (G : SimpleGraph V) (k q : ℕ) :
    SimpleGraph.PlacementCopRobber.IsEdgeCopWin
      (SimpleGraph.PlacementCopRobber.loopClosure G) k q ↔ G.HasBoundedDepthTreewidth k q :=
  SimpleGraph.PlacementCopRobber.isEdgeCopWin_loopClosure_iff_hasBoundedDepthTreewidth G k q

/-- Monotonicity of $\mathrm{CR}^k_q(G^\circ)$ on finite simple graphs for all `k, q : ℕ`. -/
theorem isEdgeCopWin_loopClosure_iff_isMonEdgeCopWin {V : Type*} [Finite V]
    (G : SimpleGraph V) (k q : ℕ) :
    SimpleGraph.PlacementCopRobber.IsEdgeCopWin
      (SimpleGraph.PlacementCopRobber.loopClosure G) k q ↔
      SimpleGraph.PlacementCopRobber.IsMonEdgeCopWin
        (SimpleGraph.PlacementCopRobber.loopClosure G) k q :=
  SimpleGraph.PlacementCopRobber.isEdgeCopWin_loopClosure_iff_isMonEdgeCopWin G k q

/-- Full biconditional between $\mathrm{mon\text{-}CR}^k_q(G)$ on `Graph.ofSimpleGraph G` and
`(k, q)`-bounded-depth treewidth for `1 ≤ k` and `1 ≤ q` on finite simple graphs. -/
theorem isMonEdgeCopWin_ofSimpleGraph_iff_hasBoundedDepthTreewidth {V : Type*} [Finite V]
    (G : SimpleGraph V) {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    SimpleGraph.PlacementCopRobber.IsMonEdgeCopWin (Graph.ofSimpleGraph G) k q ↔
      G.HasBoundedDepthTreewidth k q :=
  ⟨fun h ↦ hasBoundedDepthTreewidth_of_isEdgeCopWin_loopClosure
      ((isEdgeCopWin_ofSimpleGraph_iff_loopClosure G hk hq).mp h.isEdgeCopWin),
    isMonEdgeCopWin_ofSimpleGraph_of_hasBoundedDepthTreewidth⟩

/-- Characterization of $\mathrm{CR}^k_q(G)$ via bounded-depth treewidth for `1 ≤ k` and
`1 ≤ q` on finite simple graphs. -/
theorem isEdgeCopWin_ofSimpleGraph_iff_hasBoundedDepthTreewidth {V : Type*} [Finite V]
    (G : SimpleGraph V) {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    SimpleGraph.PlacementCopRobber.IsEdgeCopWin (Graph.ofSimpleGraph G) k q ↔
      G.HasBoundedDepthTreewidth k q :=
  (isEdgeCopWin_ofSimpleGraph_iff_loopClosure G hk hq).trans
    (isEdgeCopWin_loopClosure_iff_hasBoundedDepthTreewidth G k q)

private theorem not_edgeCopWinFrom_empty_of_zero {V β : Type*} {H : Graph V β} {k : ℕ}
    {X : Set V} {e : β} {rem : ℕ}
    (h : SimpleGraph.PlacementCopRobber.EdgeCopWinFrom H k X e rem) (he : e ∈ E(H))
    (hinc : ∃ v : V, H.Inc e v) (hX : X = ∅) (hz : k = 0 ∨ rem = 0) : False := by
  induction h with
  | @drop X X' e rem hsub _ _ ih =>
    have hX' : X' = ∅ := subset_empty_iff.mp (hX ▸ hsub)
    obtain ⟨v, hv⟩ := hinc
    have hnc : ¬ SimpleGraph.PlacementCopRobber.IsCapturedBy H X' e := by
      rw [hX', SimpleGraph.PlacementCopRobber.isCapturedBy_iff]
      intro hcap; exact hcap v hv
    exact ih e (mem_edgeComponent_self he) hnc he ⟨v, hv⟩ hX' hz
  | @place X w e rem hfin hcard _ _ =>
    rcases hz with rfl | hrem
    · have hpos : 0 < (insert w X).ncard := (ncard_pos hfin).mpr ⟨w, mem_insert w X⟩
      omega
    · simp at hrem

/-- Monotonicity of the edge-robber game $\mathrm{CR}^k_q(G)$ on `Graph.ofSimpleGraph G` for all
`k, q : ℕ` on finite simple graphs. -/
theorem isEdgeCopWin_ofSimpleGraph_iff_isMonEdgeCopWin {V : Type*} [Finite V]
    (G : SimpleGraph V) (k q : ℕ) :
    SimpleGraph.PlacementCopRobber.IsEdgeCopWin (Graph.ofSimpleGraph G) k q ↔
      SimpleGraph.PlacementCopRobber.IsMonEdgeCopWin (Graph.ofSimpleGraph G) k q := by
  refine ⟨fun h ↦ ?_, SimpleGraph.PlacementCopRobber.IsMonEdgeCopWin.isEdgeCopWin⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine isMonEdgeCopWin_iff.mpr fun e he ↦ False.elim ?_
    obtain ⟨u, _, huv⟩ := (Graph.ofSimpleGraph G).exists_isLink_of_mem_edgeSet he
    exact not_edgeCopWinFrom_empty_of_zero ((isEdgeCopWin_iff.mp h) e he) he ⟨u, huv.inc_left⟩ rfl
      (Or.inl rfl)
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · refine isMonEdgeCopWin_iff.mpr fun e he ↦ False.elim ?_
      obtain ⟨u, _, huv⟩ := (Graph.ofSimpleGraph G).exists_isLink_of_mem_edgeSet he
      exact not_edgeCopWinFrom_empty_of_zero ((isEdgeCopWin_iff.mp h) e he) he ⟨u, huv.inc_left⟩
        rfl (Or.inr rfl)
    · exact isMonEdgeCopWin_ofSimpleGraph_of_hasBoundedDepthTreewidth
        ((isEdgeCopWin_ofSimpleGraph_iff_hasBoundedDepthTreewidth G hk hq).mp h)

/-- For $k, q \ge 1$ and any finite simple graph $G$, the following seven conditions are
equivalent:
1. $G$ admits a tree decomposition of width at most $k - 1$ and depth at most $q$.
2. $G^\circ$ admits a tree decomposition of width at most $k - 1$ and depth at most $q$.
3. $G^\circ$ admits an exact pre-tree decomposition of width at most $k - 1$ and depth at most $q$.
4. The cop player wins $\mathrm{mon\text{-}CR}^k_q(G^\circ)$.
5. The cop player wins $\mathrm{CR}^k_q(G^\circ)$.
6. The cop player wins $\mathrm{mon\text{-}CR}^k_q(G)$.
7. The cop player wins $\mathrm{CR}^k_q(G)$. -/
theorem boundedDepthTreewidth_cops_tfae {V : Type*} [Finite V] (G : SimpleGraph V)
    {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    [G.HasBoundedDepthTreewidth k q,
     HasGraphBoundedDepthTreewidth (SimpleGraph.PlacementCopRobber.loopClosure G) k q,
     ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n)
       (β_bag : Fin n → Set V) (γ : Fin n → Fin n → Set (Sym2 V)),
       SimpleGraph.PlacementCopRobber.IsExactPreTreeDecomp
         (SimpleGraph.PlacementCopRobber.loopClosure G) hT r β_bag γ ∧
         SimpleGraph.PlacementCopRobber.HasPreTdWidthLe β_bag k ∧
         SimpleGraph.PlacementCopRobber.HasPreTdDepthLe hT r β_bag q,
     SimpleGraph.PlacementCopRobber.IsMonEdgeCopWin
       (SimpleGraph.PlacementCopRobber.loopClosure G) k q,
     SimpleGraph.PlacementCopRobber.IsEdgeCopWin
       (SimpleGraph.PlacementCopRobber.loopClosure G) k q,
     SimpleGraph.PlacementCopRobber.IsMonEdgeCopWin (Graph.ofSimpleGraph G) k q,
     SimpleGraph.PlacementCopRobber.IsEdgeCopWin (Graph.ofSimpleGraph G) k q].TFAE := by
  tfae_have 1 ↔ 2 := hasBoundedDepthTreewidth_iff_loopClosure G k q
  tfae_have 1 ↔ 3 := hasBoundedDepthTreewidth_iff_exists_isExactPreTreeDecomp hk hq
  tfae_have 1 ↔ 4 := (isMonEdgeCopWin_loopClosure_iff_hasBoundedDepthTreewidth G k q).symm
  tfae_have 1 ↔ 5 := (isEdgeCopWin_loopClosure_iff_hasBoundedDepthTreewidth G k q).symm
  tfae_have 1 ↔ 6 := (isMonEdgeCopWin_ofSimpleGraph_iff_hasBoundedDepthTreewidth G hk hq).symm
  tfae_have 1 ↔ 7 := (isEdgeCopWin_ofSimpleGraph_iff_hasBoundedDepthTreewidth G hk hq).symm
  tfae_finish

/-! ### 3. Counting Homomorphisms and Distinguishing Closure -/

/-- For integers $k, q \ge 1$, the graph class of finite simple graphs on which the cop player wins
$\mathrm{CR}^k_q(G)$ is homomorphism distinguishing closed. -/
theorem isHomDistinguishingClosed_isEdgeCopWin_ofSimpleGraph.{u} {k q : ℕ}
    (hk : 1 ≤ k) (hq : 1 ≤ q) :
    SimpleGraph.IsHomDistinguishingClosed.{u}
      (fun {U : Type u} (G : SimpleGraph U) ↦
        SimpleGraph.PlacementCopRobber.IsEdgeCopWin (Graph.ofSimpleGraph G) k q) :=
  SimpleGraph.isHomDistinguishingClosed_of_iff_isVertexPlacementCopWin hk hq _ fun G ↦
    (isEdgeCopWin_ofSimpleGraph_iff_loopClosure G hk hq).trans
      (isEdgeCopWin_loopClosure_iff_isVertexPlacementCopWin G k q)

/-- For integers $k, q \ge 1$, the graph class of finite simple graphs on which the cop player wins
$\mathrm{mon\text{-}CR}^k_q(G)$ is homomorphism distinguishing closed. -/
theorem isHomDistinguishingClosed_isMonEdgeCopWin_ofSimpleGraph.{u} {k q : ℕ}
    (hk : 1 ≤ k) (hq : 1 ≤ q) :
    SimpleGraph.IsHomDistinguishingClosed.{u}
      (fun {U : Type u} (G : SimpleGraph U) ↦
        SimpleGraph.PlacementCopRobber.IsMonEdgeCopWin (Graph.ofSimpleGraph G) k q) :=
  (isHomDistinguishingClosed_isEdgeCopWin_ofSimpleGraph hk hq).of_iff fun G ↦
    isEdgeCopWin_ofSimpleGraph_iff_isMonEdgeCopWin G k q

/-- For all integers $k, q \ge 0$, the bounded-depth treewidth class $\mathcal{T}^k_q$
(`SimpleGraph.HasBoundedDepthTreewidth k q`) is homomorphism distinguishing closed. -/
theorem isHomDistinguishingClosed_hasBoundedDepthTreewidth.{u} (k q : ℕ) :
    SimpleGraph.IsHomDistinguishingClosed.{u}
      (fun {U : Type u} (G : SimpleGraph U) ↦ G.HasBoundedDepthTreewidth k q) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact SimpleGraph.isHomDistinguishingClosed_isEmpty.of_iff fun F ↦
      F.hasBoundedDepthTreewidth_zero_left_iff.symm
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact SimpleGraph.isHomDistinguishingClosed_isEmpty.of_iff fun F ↦
        F.hasBoundedDepthTreewidth_zero_right_iff.symm
    · exact (isHomDistinguishingClosed_isEdgeCopWin_ofSimpleGraph hk hq).of_iff fun F ↦
        isEdgeCopWin_ofSimpleGraph_iff_hasBoundedDepthTreewidth F hk hq

/-- For all $k, q \in \mathbb{N}$, the class of finite simple graphs on which $k$ cops win with at
most $q$ placements via a monotone vertex-robber strategy is homomorphism distinguishing closed. -/
theorem isHomDistinguishingClosed_isMonVertexPlacementCopWin.{u} (k q : ℕ) :
    SimpleGraph.IsHomDistinguishingClosed.{u}
      (fun {U : Type u} (G : SimpleGraph U) ↦ G.IsMonVertexPlacementCopWin k q) :=
  (isHomDistinguishingClosed_hasBoundedDepthTreewidth k q).of_iff fun F ↦
    (isMonVertexPlacementCopWin_iff_hasBoundedDepthTreewidth F k q).symm

end Papers.arxiv_2402_09139
