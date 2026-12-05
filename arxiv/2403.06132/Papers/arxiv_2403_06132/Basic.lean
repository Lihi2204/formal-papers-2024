module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Musawi, S. H. Jafari, "Connectivity
   of $3$-distance graphs", arXiv:2403.06132v1, https://arxiv.org/abs/2403.06132v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import Mathlib.Combinatorics.SimpleGraph.Paths
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Foundational Infrastructure for $3$-Distance Graphs

Foundational definitions, $3$-induced subgraph transfer theorems, model trees, inner-node
geometry, and unicyclic cycle-retraction decomposition under standard Lean axioms for
S. R. Musawi and S. H. Jafari, *Connectivity of $3$-distance graphs* (`arXiv:2403.06132v1`).

## Main declarations

- Subgraph distance & power difference: `edistToSubgraph`, `distToSubgraph`,
  `exists_mem_dist_eq_distToSubgraph`, `distGraph_adj_iff_graphPower`,
  `edgeSet_distGraph_eq_sdiff_graphPower`.
- $t$-induced subgraphs/copies: `IsTInduced`, `isTInduced_one_iff_isInduced`, `IsTInduced.anti`,
  `IsTInduced.map_hom`, `edist_coe_eq_of_isAcyclic_of_preconnected`,
  `isTInduced_of_isTree_of_connected`, `IsTInducedCopy`, `HasThreeInducedCopy`,
  `hasThreeInducedCopy_iff_exists_subgraph`.
- Connectivity transfer: `distGraph_three_connected_of_isTInduced`,
  `distGraph_three_connected_of_isTInducedCopy`, `distGraph_three_connected_of_five_le_dist`,
  `distGraph_three_connected_of_dist_eq_five`.
- Model tree $H_t$: `HtVert`, `htGraph`, `htDist`, `htGraph_dist_eq`, `htGraph_isTree`,
  `htGraph_dist_a1_b1`, `distGraph_three_htGraph_connected`,
  `not_connected_distGraph_three_htGraph_of_dvd`, `distGraph_three_htGraph_connected_iff`.
- Generalized double stars & inner nodes: `GDSVert`, `generalizedDoubleStar`,
  `generalizedDoubleStar_isTree`, `IsInnerNode`, `isInnerNode_iff_degree`,
  `not_isInnerNode_generalizedDoubleStar`, `IsInnerNode.exists_branches_ne`,
  `exists_htGraph_embedding_of_isPath`, `hasThreeInducedCopy_htGraph_of_isInnerNode`.
- Unicyclic structure & projection: `cycleVerts`, `cycleEdges`,
  `deleteEdges_cycleEdges_isAcyclic`, `isoCycleGraphOfIsCycle`, `isInduced_toSubgraph_of_isCycle`,
  `edist_coe_toSubgraph_of_isCycle`, `isTInduced_toSubgraph_of_isCycle`, `unicyclicProj`,
  `unicyclic_dist_eq_of_proj_ne`, `unicyclic_dist_eq_of_proj_eq`, `unicyclic_dist_eq`.

## Source correspondence

Introduction (`main.tex`, lines 74–83) and Section 2 (`main.tex`, lines 107–166): `IsTInduced`,
`distGraph_three_connected_of_isTInduced`,
`distGraph_three_connected_of_dist_eq_five`, `htGraph` &
`distGraph_three_htGraph_connected`, `generalizedDoubleStar`, `IsInnerNode`,
`not_isInnerNode_generalizedDoubleStar`, `hasThreeInducedCopy_htGraph_of_isInnerNode`.

## Formalization Notes

In `\label{lem24}` (`main.tex`, line 149, `arXiv:2403.06132v1`),
the hypothesis is printed as $\gcd(t, 3) \ne 1$, whereas the proof analyzes $t = 3k + 1, 3k + 2$
and `\label{the27}` invokes it for $3 \nmid t$; when $3 \mid t$ (e.g. $t = 3$), $D_3(H_t)$ is
disconnected (`not_connected_distGraph_three_htGraph_of_dvd`), and
`distGraph_three_htGraph_connected_iff` proves the sharp equivalence $\gcd(t, 3) = 1$.
-/

@[expose] public section

namespace Papers.arxiv_2403_06132

open SimpleGraph

/-! ### 1. Vertex-to-Subgraph Distance and Power-Difference Identity -/

section SubgraphDistance

variable {V : Type*}

/-- Extended distance from `x` to subgraph `H` (`⊤` when no vertex of `H` is reachable). -/
noncomputable def edistToSubgraph (G : SimpleGraph V) (H : G.Subgraph) (x : V) : ℕ∞ :=
  ⨅ y : H.verts, G.edist x y.1

/-- Definitional expansion of `edistToSubgraph`. -/
theorem edistToSubgraph_def (G : SimpleGraph V) (H : G.Subgraph) (x : V) :
    edistToSubgraph G H x = ⨅ y : H.verts, G.edist x y.1 := rfl

/-- Natural-number distance from `x` to subgraph `H`, via `ENat.toNat`. -/
noncomputable def distToSubgraph (G : SimpleGraph V) (H : G.Subgraph) (x : V) : ℕ :=
  (edistToSubgraph G H x).toNat

/-- Definitional expansion of `distToSubgraph`. -/
theorem distToSubgraph_def (G : SimpleGraph V) (H : G.Subgraph) (x : V) :
    distToSubgraph G H x = (edistToSubgraph G H x).toNat := rfl

/-- Every `y ∈ H.verts` upper-bounds `edistToSubgraph G H x` by `G.edist x y`. -/
theorem edistToSubgraph_le_of_mem {G : SimpleGraph V} {H : G.Subgraph} {x y : V}
    (hy : y ∈ H.verts) : edistToSubgraph G H x ≤ G.edist x y :=
  iInf_le (fun z : H.verts ↦ G.edist x z.1) ⟨y, hy⟩

@[simp, grind =]
theorem edistToSubgraph_eq_zero_iff {G : SimpleGraph V} {H : G.Subgraph} {x : V} :
    edistToSubgraph G H x = 0 ↔ x ∈ H.verts := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ nonpos_iff_eq_zero.mp ?_⟩
  · by_contra hx
    have hle : (1 : ℕ∞) ≤ edistToSubgraph G H x := le_iInf fun y ↦
      Order.one_le_iff_pos.mpr (G.edist_pos_of_ne fun hxy ↦ hx (hxy ▸ y.2))
    exact absurd (h0 ▸ hle) (by decide)
  · simpa only [SimpleGraph.edist_self] using edistToSubgraph_le_of_mem (G := G) (x := x) hx

/-- `edistToSubgraph G H x = ⊤` iff no vertex of `H` is reachable from `x`. -/
theorem edistToSubgraph_eq_top_iff {G : SimpleGraph V} {H : G.Subgraph} {x : V} :
    edistToSubgraph G H x = ⊤ ↔ ∀ y ∈ H.verts, ¬G.Reachable x y := by
  rw [edistToSubgraph_def, iInf_eq_top]
  exact ⟨fun h y hy hr ↦ edist_ne_top_iff_reachable.mpr hr (h ⟨y, hy⟩),
    fun h ⟨y, hy⟩ ↦ edist_eq_top_of_not_reachable (h y hy)⟩

/-- Attainment of `edistToSubgraph` when `H.verts` is nonempty. -/
theorem exists_mem_edist_eq_edistToSubgraph {G : SimpleGraph V} {H : G.Subgraph}
    (hH : H.verts.Nonempty) (x : V) : ∃ y ∈ H.verts, G.edist x y = edistToSubgraph G H x := by
  obtain ⟨y₀, hy₀⟩ := hH
  obtain ⟨⟨y, hy⟩, hyeq⟩ := csInf_mem (⟨G.edist x y₀, ⟨⟨y₀, hy₀⟩, rfl⟩⟩ :
    (Set.range fun y : H.verts ↦ G.edist x y.1).Nonempty)
  exact ⟨y, hy, hyeq⟩

/-- On connected `G` with `H.verts.Nonempty`, `distToSubgraph` is attained at a minimizer. -/
theorem exists_mem_dist_eq_distToSubgraph {G : SimpleGraph V} (hG : G.Connected) {H : G.Subgraph}
    (hH : H.verts.Nonempty) (x : V) :
    ∃ y ∈ H.verts, edistToSubgraph G H x = G.dist x y ∧ distToSubgraph G H x = G.dist x y ∧
      ∀ z ∈ H.verts, G.dist x y ≤ G.dist x z := by
  obtain ⟨y, hy, hyeq⟩ := exists_mem_edist_eq_edistToSubgraph (G := G) hH x
  have hcoe : (G.dist x y : ℕ∞) = G.edist x y := (hG x y).coe_dist_eq_edist
  refine ⟨y, hy, hyeq.symm.trans hcoe.symm, ?_, fun z hz ↦ Nat.cast_le (α := ℕ∞).mp ?_⟩
  · rw [distToSubgraph_def, ← hyeq, ← hcoe, ENat.toNat_natCast]
  · rw [hcoe, (hG x z).coe_dist_eq_edist, hyeq]; exact edistToSubgraph_le_of_mem hz

/-- On connected `G`, `distToSubgraph G H x ≤ G.dist x y` for every `y ∈ H.verts`. -/
theorem distToSubgraph_le_of_mem {G : SimpleGraph V} (hG : G.Connected) {H : G.Subgraph}
    {x y : V} (hy : y ∈ H.verts) : distToSubgraph G H x ≤ G.dist x y := by
  obtain ⟨_, _, _, hweq, hwmin⟩ := exists_mem_dist_eq_distToSubgraph hG ⟨y, hy⟩ x
  exact hweq ▸ hwmin y hy

/-- Adjacency in `G.distGraph k` (`1 ≤ k`) as `G.graphPower k` minus `G.graphPower (k - 1)`. -/
theorem distGraph_adj_iff_graphPower (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) {u v : V} :
    (G.distGraph k).Adj u v ↔ (G.graphPower k).Adj u v ∧ ¬(G.graphPower (k - 1)).Adj u v := by
  simp only [distGraph_adj, graphPower_adj, not_and, not_le]
  refine ⟨fun ⟨hne, hed⟩ ↦ ⟨⟨hne, hed.le⟩, fun _ ↦ by rw [hed, Nat.cast_lt]; omega⟩,
    fun ⟨⟨hne, hle⟩, hgt⟩ ↦ ⟨hne, ?_⟩⟩
  have hlt := hgt hne
  lift G.edist u v to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle with d
  rw [Nat.cast_le] at hle; rw [Nat.cast_lt] at hlt; rw [Nat.cast_inj]; omega

/-- Edge-set difference identity $E(D_k(G)) = E(G^k) \setminus E(G^{k-1})$ for $k \ge 1$. -/
theorem edgeSet_distGraph_eq_sdiff_graphPower (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    (G.distGraph k).edgeSet = (G.graphPower k).edgeSet \ (G.graphPower (k - 1)).edgeSet := by
  ext e; induction e using Sym2.ind with
  | _ u v => simp only [Set.mem_sdiff, mem_edgeSet]; exact distGraph_adj_iff_graphPower G hk

end SubgraphDistance

/-! ### 2. $t$-Induced Subgraphs and $t$-Induced Copies -/

section TInduced

variable {W V : Type*}

/-- Subgraph `H` of `G` is `$t$-induced` if `H.coe.edist x y = G.edist x.1 y.1` when `≤ t`. -/
def IsTInduced (G : SimpleGraph V) (H : G.Subgraph) (t : ℕ) : Prop :=
  ∀ ⦃x y : H.verts⦄, G.edist x.1 y.1 ≤ t → H.coe.edist x y = G.edist x.1 y.1

@[simp, grind =]
theorem isTInduced_def (G : SimpleGraph V) (H : G.Subgraph) (t : ℕ) :
    IsTInduced G H t ↔
      ∀ ⦃x y : H.verts⦄, G.edist x.1 y.1 ≤ t → H.coe.edist x y = G.edist x.1 y.1 := Iff.rfl

/-- On connected `G`, `IsTInduced G H t` iff `H.coe.dist` matches `G.dist` up to `t`. -/
theorem isTInduced_iff_dist {G : SimpleGraph V} (hG : G.Connected) {H : G.Subgraph} {t : ℕ} :
    IsTInduced G H t ↔ ∀ x y : H.verts, G.dist x.1 y.1 ≤ t → H.coe.dist x y = G.dist x.1 y.1 := by
  refine ⟨fun h x y hle ↦ ?_, fun h x y hle ↦ ?_⟩
  · have hed : G.edist x.1 y.1 ≤ t := (hG x.1 y.1).coe_dist_eq_edist ▸ Nat.cast_le.mpr hle
    have heq := (h hed).trans (hG x.1 y.1).coe_dist_eq_edist.symm
    rw [SimpleGraph.dist, heq, ENat.toNat_natCast]
  · rw [← (hG x.1 y.1).coe_dist_eq_edist] at hle ⊢; have hdeq := h x y (Nat.cast_le.mp hle)
    by_cases hxy : x = y; · subst hxy; simp
    · have hpos : 0 < G.dist x.1 y.1 := hG.pos_dist_of_ne (Subtype.coe_ne_coe.mpr hxy)
      rw [← (Reachable.of_dist_ne_zero (by omega) : H.coe.Reachable x y).coe_dist_eq_edist, hdeq]

/-- A subgraph is $1$-induced iff it is an induced subgraph. -/
theorem isTInduced_one_iff_isInduced {G : SimpleGraph V} {H : G.Subgraph} :
    IsTInduced G H 1 ↔ H.IsInduced := by
  refine ⟨fun h v hv w hw hadj ↦ ?_, fun h x y hle ↦ ?_⟩
  · have hed : G.edist v w = 1 := edist_eq_one_iff_adj.mpr hadj
    exact edist_eq_one_iff_adj.mp (hed ▸ h (x := ⟨v, hv⟩) (y := ⟨w, hw⟩) (by simp [hed]))
  · rw [Nat.cast_one, edist_le_one_iff_adj_or_eq] at hle; rcases hle with hadj | heq
    · rw [edist_eq_one_iff_adj.mpr (h x.2 y.2 hadj), edist_eq_one_iff_adj.mpr hadj]
    · obtain rfl : x = y := Subtype.ext heq; simp

/-- Antitonicity: `s ≤ t → IsTInduced G H t → IsTInduced G H s`. -/
theorem IsTInduced.anti {G : SimpleGraph V} {H : G.Subgraph} {s t : ℕ} (hst : s ≤ t)
    (h : IsTInduced G H t) : IsTInduced G H s :=
  fun _ _ hle ↦ h (hle.trans (Nat.cast_le.mpr hst))

/-- Every `t`-induced subgraph with `1 ≤ t` is induced. -/
theorem IsTInduced.isInduced {G : SimpleGraph V} {H : G.Subgraph} {t : ℕ} (ht : 1 ≤ t)
    (h : IsTInduced G H t) : H.IsInduced := isTInduced_one_iff_isInduced.mp (h.anti ht)

/-- Transitivity of `IsTInduced` along `K : H.coe.Subgraph`. -/
theorem IsTInduced.map_hom {G : SimpleGraph V} {H : G.Subgraph} {K : H.coe.Subgraph} {t : ℕ}
    (hH : IsTInduced G H t) (hK : IsTInduced H.coe K t) : IsTInduced G (K.map H.hom) t := by
  intro a b hle; let e := (H.hom.toCopy H.hom_injective).isoSubgraphMap K
  obtain ⟨⟨x, hxK⟩, rfl⟩ : ∃ x : K.verts, e x = a := ⟨e.symm a, e.apply_symm_apply a⟩
  obtain ⟨⟨y, hyK⟩, rfl⟩ : ∃ y : K.verts, e y = b := ⟨e.symm b, e.apply_symm_apply b⟩
  change G.edist x.1 y.1 ≤ t at hle
  change (K.map H.hom).coe.edist (e ⟨x, hxK⟩) (e ⟨y, hyK⟩) = G.edist x.1 y.1
  have hxyH := hH hle; rw [e.edist_eq, hK (hxyH.trans_le hle), hxyH]

/-- A `t`-induced subgraph preserves and reflects `distGraph k` adjacency for `k ≤ t`. -/
theorem IsTInduced.distGraph_adj_iff {G : SimpleGraph V} {H : G.Subgraph} {t k : ℕ}
    (h : IsTInduced G H t) (hk : k ≤ t) {x y : H.verts} :
    (H.coe.distGraph k).Adj x y ↔ (G.distGraph k).Adj x.1 y.1 := by
  simp only [distGraph_adj, Subtype.coe_ne_coe.symm]
  exact ⟨fun ⟨hne, hed⟩ ↦ ⟨hne, by
      rw [← h ((H.hom.edist_le x y).trans (hed.le.trans (Nat.cast_le.mpr hk))), hed]⟩,
    fun ⟨hne, hed⟩ ↦ ⟨hne, by rw [h (hed.le.trans (Nat.cast_le.mpr hk)), hed]⟩⟩

/-- Embedding `H.coe.distGraph k ↪g G.distGraph k` for a `t`-induced subgraph (`k ≤ t`). -/
def IsTInduced.distGraphEmbedding {G : SimpleGraph V} {H : G.Subgraph} {t k : ℕ}
    (h : IsTInduced G H t) (hk : k ≤ t) : H.coe.distGraph k ↪g G.distGraph k where
  toEmbedding := Function.Embedding.subtype _
  map_rel_iff' := by exact (h.distGraph_adj_iff hk).symm

@[simp]
theorem IsTInduced.distGraphEmbedding_apply {G : SimpleGraph V} {H : G.Subgraph} {t k : ℕ}
    (h : IsTInduced G H t) (hk : k ≤ t) (u : H.verts) : h.distGraphEmbedding hk u = u.1 := rfl

/-- Every copy of a preconnected graph into an acyclic graph is isometric. -/
theorem edist_eq_of_isAcyclic_of_copy {P : SimpleGraph W} {G : SimpleGraph V}
    (hG : G.IsAcyclic) (hP : P.Preconnected) (f : Copy P G) (u v : W) :
    P.edist u v = G.edist (f u) (f v) := by
  refine le_antisymm ?_ (f.toHom.edist_le u v)
  obtain ⟨p, hp, _⟩ := (hP u v).exists_path_of_dist
  have hrG : G.Reachable (f.toHom u) (f.toHom v) := (hP u v).map f.toHom
  obtain ⟨q, hq, hqlen⟩ := hrG.exists_path_of_dist
  have hpq : p.map f.toHom = q := Subtype.mk.inj
    ((hG.subsingleton_path (f.toHom u) (f.toHom v)).elim ⟨_, hp.map f.injective⟩ ⟨q, hq⟩)
  have hlen : p.length = G.dist (f.toHom u) (f.toHom v) := by
    rw [← p.length_map f.toHom, hpq, hqlen]
  exact (P.edist_le p).trans_eq ((congrArg Nat.cast hlen).trans hrG.coe_dist_eq_edist)

/-- Every preconnected subgraph of an acyclic graph is isometric in `edist`. -/
theorem edist_coe_eq_of_isAcyclic_of_preconnected {G : SimpleGraph V} (hG : G.IsAcyclic)
    {H : G.Subgraph} (hH : H.Preconnected) (x y : H.verts) : H.coe.edist x y = G.edist x.1 y.1 :=
  edist_eq_of_isAcyclic_of_copy hG hH H.coeCopy x y

/-- Every preconnected subgraph of an acyclic graph is `$t$-induced` for all `t`. -/
theorem isTInduced_of_isAcyclic_of_preconnected {G : SimpleGraph V} (hG : G.IsAcyclic)
    {H : G.Subgraph} (hH : H.Preconnected) (t : ℕ) : IsTInduced G H t :=
  fun x y _ ↦ edist_coe_eq_of_isAcyclic_of_preconnected hG hH x y

/-- Every connected subgraph of a tree is `$t$-induced` for all `t`. -/
theorem isTInduced_of_isTree_of_connected {G : SimpleGraph V} (hG : G.IsTree)
    {H : G.Subgraph} (hH : H.Connected) (t : ℕ) : IsTInduced G H t :=
  isTInduced_of_isAcyclic_of_preconnected hG.isAcyclic hH.preconnected t

/-- Every copy of a preconnected graph into an acyclic graph upgrades to an induced embedding. -/
def embeddingOfIsAcyclicCopy {P : SimpleGraph W} {G : SimpleGraph V}
    (hG : G.IsAcyclic) (hP : P.Preconnected) (f : Copy P G) : P ↪g G where
  toEmbedding := f.toEmbedding
  map_rel_iff' {u v} := by
    rw [← edist_eq_one_iff_adj, ← edist_eq_one_iff_adj]
    change G.edist (f u) (f v) = 1 ↔ P.edist u v = 1
    rw [edist_eq_of_isAcyclic_of_copy hG hP f u v]

/-- A copy `f : Copy P G` is `$t$-induced` if it preserves extended distances up to `t`. -/
def IsTInducedCopy (t : ℕ) (P : SimpleGraph W) (G : SimpleGraph V) (f : Copy P G) : Prop :=
  ∀ ⦃u v : W⦄, G.edist (f u) (f v) ≤ t → P.edist u v = G.edist (f u) (f v)

@[simp, grind =]
theorem isTInducedCopy_def (t : ℕ) (P : SimpleGraph W) (G : SimpleGraph V) (f : Copy P G) :
    IsTInducedCopy t P G f ↔
      ∀ ⦃u v : W⦄, G.edist (f u) (f v) ≤ t → P.edist u v = G.edist (f u) (f v) := Iff.rfl

/-- `IsTInducedCopy t P G f` holds iff `f.toSubgraph` is `$t$-induced`. -/
theorem isTInducedCopy_iff_toSubgraph {t : ℕ} {P : SimpleGraph W} {G : SimpleGraph V}
    (f : Copy P G) : IsTInducedCopy t P G f ↔ IsTInduced G f.toSubgraph t := by
  have hval : ∀ u : W, (f.isoToSubgraph u).1 = f u := fun _ ↦ rfl
  refine ⟨fun hf x y hle ↦ ?_, fun hH u v hle ↦ (f.isoToSubgraph.edist_eq u v).symm.trans (hH hle)⟩
  obtain ⟨u, rfl⟩ : ∃ u : W, f.isoToSubgraph u = x :=
    ⟨f.isoToSubgraph.symm x, f.isoToSubgraph.apply_symm_apply x⟩
  obtain ⟨w, rfl⟩ : ∃ w : W, f.isoToSubgraph w = y :=
    ⟨f.isoToSubgraph.symm y, f.isoToSubgraph.apply_symm_apply y⟩
  rw [f.isoToSubgraph.edist_eq u w, hval u, hval w]; exact hf (by rwa [← hval u, ← hval w])

/-- Every copy of a preconnected graph in an acyclic graph is `$t$-induced` for all `t`. -/
theorem isTInducedCopy_of_isAcyclic_of_preconnected {P : SimpleGraph W} {G : SimpleGraph V}
    (hG : G.IsAcyclic) (hP : P.Preconnected) (f : Copy P G) (t : ℕ) : IsTInducedCopy t P G f :=
  fun u v _ ↦ edist_eq_of_isAcyclic_of_copy hG hP f u v

/-- Predicate asserting that `G` contains a $3$-induced subgraph isomorphic to `P`. -/
def HasThreeInducedCopy (P : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ f : Copy P G, IsTInducedCopy 3 P G f

/-- Definitional expansion of `HasThreeInducedCopy`. -/
theorem hasThreeInducedCopy_def (P : SimpleGraph W) (G : SimpleGraph V) :
    HasThreeInducedCopy P G ↔ ∃ f : Copy P G, IsTInducedCopy 3 P G f := Iff.rfl

/-- `HasThreeInducedCopy P G` iff `G` has a $3$-induced subgraph isomorphic to `P`. -/
theorem hasThreeInducedCopy_iff_exists_subgraph {P : SimpleGraph W} {G : SimpleGraph V} :
    HasThreeInducedCopy P G ↔ ∃ H : G.Subgraph, IsTInduced G H 3 ∧ Nonempty (P ≃g H.coe) := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f.toSubgraph, (isTInducedCopy_iff_toSubgraph f).mp hf,
    ⟨f.isoToSubgraph⟩⟩, ?_⟩
  rintro ⟨H, hInd, ⟨e⟩⟩; refine ⟨H.coeCopy.comp e.toCopy, fun u v hle ↦ ?_⟩
  change G.edist (e u).1 (e v).1 ≤ 3 at hle; exact (e.edist_eq u v).symm.trans (hInd hle)

private lemma hasThreeInducedCopy_map {A B C D : Type*} {PA : SimpleGraph A}
    {PB : SimpleGraph B} {GC : SimpleGraph C} {GD : SimpleGraph D}
    (e1 : PA ≃g PB) (e2 : GC ≃g GD) : HasThreeInducedCopy PA GC → HasThreeInducedCopy PB GD := by
  rintro ⟨f, hf⟩; refine ⟨(e2.toCopy.comp f).comp e1.symm.toCopy, fun u v hle ↦ ?_⟩
  change GD.edist (e2 (f (e1.symm u))) (e2 (f (e1.symm v))) ≤ 3 at hle
  change PB.edist u v = GD.edist (e2 (f (e1.symm u))) (e2 (f (e1.symm v)))
  rw [e2.edist_eq] at hle ⊢; exact (e1.symm.edist_eq u v).symm.trans (hf hle)

/-- Graph isomorphisms preserve `HasThreeInducedCopy`. -/
theorem hasThreeInducedCopy_congr {W₁ W₂ V₁ V₂ : Type*}
    {P₁ : SimpleGraph W₁} {P₂ : SimpleGraph W₂} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (eP : P₁ ≃g P₂) (eG : G₁ ≃g G₂) : HasThreeInducedCopy P₁ G₁ ↔ HasThreeInducedCopy P₂ G₂ :=
  ⟨hasThreeInducedCopy_map eP eG, hasThreeInducedCopy_map eP.symm eG.symm⟩

end TInduced

/-! ### 3. Connectivity Transfer from $3$-Induced Subgraphs -/

section ConnectivityTransfer

variable {W V : Type*}

private lemma connected_of_distGraph_connected {G : SimpleGraph V} {k : ℕ}
    (hDk : (G.distGraph k).Connected) : G.Connected := by
  let _ : Nonempty V := hDk.nonempty; refine ⟨fun u v ↦ ?_⟩; obtain ⟨p⟩ := hDk u v
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b _ hadj _ ih =>
    exact (reachable_of_edist_ne_top ((distGraph_adj.mp hadj).2 ▸ ENat.natCast_ne_top k)).trans ih

private lemma exists_mem_verts_dist_eq_three_of_walk {G : SimpleGraph V} (hG : G.Connected)
    {H : G.Subgraph} {x : V} {u v : H.verts} (q : H.coe.Walk u v)
    (hu : G.dist x u.1 ≤ 2) (hv : 3 ≤ G.dist x v.1) : ∃ w ∈ H.verts, G.dist x w = 3 := by
  induction q with
  | nil => omega
  | @cons a b _ hadj _ ih =>
    have hstep : G.dist x b.1 ≤ G.dist x a.1 + 1 := by
      simpa only [dist_eq_one_iff_adj.mpr (H.adj_sub hadj)] using
        hG.dist_triangle (u := x) (v := a.1) (w := b.1)
    by_cases hb3 : G.dist x b.1 = 3; · exact ⟨b.1, b.2, hb3⟩
    · exact ih (by omega) hv

/-- Connectivity transfer from a $3$-induced subgraph `H` preserving distances up to $3$. -/
theorem distGraph_three_connected_of_isTInduced {G : SimpleGraph V}
    (hG : G.Connected) (H : G.Subgraph) (hInd : IsTInduced G H 3)
    (hD3H : (H.coe.distGraph 3).Connected)
    (hFar : ∀ x, x ∉ H.verts → ∃ y ∈ H.verts, 3 ≤ G.dist x y) : (G.distGraph 3).Connected := by
  have hHConn : H.coe.Connected := connected_of_distGraph_connected hD3H
  have hHne : H.verts.Nonempty := Set.nonempty_coe_sort.mp hD3H.nonempty
  have hInH : ∀ u v : H.verts, (G.distGraph 3).Reachable u.1 v.1 := fun u v ↦
    (hD3H u v).map (hInd.distGraphEmbedding (le_rfl : 3 ≤ 3)).toHom
  have hToH : ∀ n x, distToSubgraph G H x = n → ∃ w ∈ H.verts, (G.distGraph 3).Reachable x w := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hxn; obtain ⟨y, hy, _, hyeq, _⟩ := exists_mem_dist_eq_distToSubgraph hG hHne x
      have hyx : G.dist x y = n := hyeq.symm.trans hxn
      by_cases hn0 : n = 0
      · exact ⟨x, (hG.dist_eq_zero_iff.mp (hyx.trans hn0)) ▸ hy, Reachable.refl x⟩
      · by_cases hn3 : 3 ≤ n
        · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
          have hplen : p.length = n := hp.trans hyx; let x' := p.getVert 3
          have hd1 : G.dist x x' ≤ 3 := by
            simpa [Walk.getVert_zero, hplen, hn3] using G.dist_le (p.take 3)
          have hd2 : G.dist x' y ≤ n - 3 := by simpa [hplen] using G.dist_le (p.drop 3)
          have htri : n ≤ G.dist x x' + G.dist x' y :=
            hyx ▸ hG.dist_triangle (u := x) (v := x') (w := y)
          have hlt : distToSubgraph G H x' < n := by
            have := distToSubgraph_le_of_mem hG hy (x := x'); omega
          obtain ⟨w, hw, hrw⟩ := ih (distToSubgraph G H x') hlt x' rfl
          exact ⟨w, hw, (((hG.distGraph_adj_iff_of_pos (by omega)).mpr (by omega)).reachable).trans
            hrw⟩
        · have hxnot : x ∉ H.verts := fun hx ↦ by
            have hle0 := distToSubgraph_le_of_mem hG hx (x := x)
            rw [SimpleGraph.dist_self] at hle0; omega
          obtain ⟨z, hz, hxz⟩ := hFar x hxnot; obtain ⟨q⟩ := hHConn ⟨y, hy⟩ ⟨z, hz⟩
          have hy2 : G.dist x (⟨y, hy⟩ : H.verts).1 ≤ 2 := by change G.dist x y ≤ 2; omega
          obtain ⟨w, hw, hxw⟩ := exists_mem_verts_dist_eq_three_of_walk hG q hy2 hxz
          exact ⟨w, hw, ((hG.distGraph_adj_iff_of_pos (by omega)).mpr hxw).reachable⟩
  let _ : Nonempty V := hG.nonempty; refine ⟨fun a b ↦ ?_⟩
  obtain ⟨wa, hwa, hra⟩ := hToH _ a rfl; obtain ⟨wb, hwb, hrb⟩ := hToH _ b rfl
  exact (hra.trans (hInH ⟨wa, hwa⟩ ⟨wb, hwb⟩)).trans hrb.symm

/-- Copy formulation of `distGraph_three_connected_of_isTInduced`. -/
theorem distGraph_three_connected_of_isTInducedCopy {P : SimpleGraph W} {G : SimpleGraph V}
    (hG : G.Connected) (f : Copy P G) (hInd : IsTInducedCopy 3 P G f)
    (hD3P : (P.distGraph 3).Connected)
    (hFar : ∀ x, x ∉ Set.range f → ∃ u : W, 3 ≤ G.dist x (f u)) : (G.distGraph 3).Connected := by
  refine distGraph_three_connected_of_isTInduced hG f.toSubgraph
    ((isTInducedCopy_iff_toSubgraph f).mp hInd)
    ((f.isoToSubgraph.distGraph 3).connected_iff.mp hD3P) fun x hx ↦ ?_
  obtain ⟨u, hu⟩ := hFar x fun ⟨u, hu⟩ ↦ hx ⟨u, trivial, hu⟩
  exact ⟨f u, ⟨u, trivial, rfl⟩, hu⟩

/-- Connectivity transfer when `H` contains two vertices at distance `≥ 5` in `G`. -/
theorem distGraph_three_connected_of_five_le_dist {G : SimpleGraph V}
    (hG : G.Connected) (H : G.Subgraph) {a b : H.verts} (hG5 : 5 ≤ G.dist a.1 b.1)
    (hInd : IsTInduced G H 3) (hD3H : (H.coe.distGraph 3).Connected) :
    (G.distGraph 3).Connected := by
  refine distGraph_three_connected_of_isTInduced hG H hInd hD3H fun x _ ↦ ?_
  have htri : G.dist a.1 b.1 ≤ G.dist x a.1 + G.dist x b.1 :=
    SimpleGraph.dist_comm (G := G) (u := x) (v := a.1) ▸ hG.dist_triangle
  by_cases hxa : 3 ≤ G.dist x a.1; · exact ⟨a.1, a.2, hxa⟩
  · exact ⟨b.1, b.2, by omega⟩

/-- Connectivity transfer when `H` contains two vertices at distance $5$ in `G`. -/
theorem distGraph_three_connected_of_dist_eq_five {G : SimpleGraph V}
    (hG : G.Connected) (H : G.Subgraph) {a b : H.verts} (hG5 : G.dist a.1 b.1 = 5)
    (hInd : IsTInduced G H 3) (hD3H : (H.coe.distGraph 3).Connected) :
    (G.distGraph 3).Connected :=
  distGraph_three_connected_of_five_le_dist hG H hG5.symm.le hInd hD3H

end ConnectivityTransfer

/-! ### 4. Model Tree $H_t$ and Connectivity of $D_3(H_t)$ -/

section HtGraph

/-- Vertex type of $H_t$ ($t \in \mathbb{N}$): spine $u_0,\dots,u_t$ and branches
$a_1..a_3,b_1..b_3$. -/
inductive HtVert (t : ℕ) : Type
  | u (i : Fin (t + 1)) | a1 | a2 | a3 | b1 | b2 | b3
  deriving DecidableEq

/-- Nontriviality instance on `HtVert t`. -/
instance instNontrivialHtVert (t : ℕ) : Nontrivial (HtVert t) := ⟨⟨.a1, .a2, nofun⟩⟩

/-- Canonical equivalence `HtVert t ≃ Fin (t + 1) ⊕ Fin 6`. -/
def htVertEquiv (t : ℕ) : HtVert t ≃ Fin (t + 1) ⊕ Fin 6 where
  toFun
    | .u i => .inl i | .a1 => .inr 0 | .a2 => .inr 1 | .a3 => .inr 2
    | .b1 => .inr 3 | .b2 => .inr 4 | .b3 => .inr 5
  invFun
    | .inl i => .u i | .inr 0 => .a1 | .inr 1 => .a2 | .inr 2 => .a3
    | .inr 3 => .b1 | .inr 4 => .b2 | .inr 5 => .b3
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with i | j
    · rfl
    · fin_cases j <;> rfl

/-- Finite type instance on `HtVert t`. -/
instance instFintypeHtVert (t : ℕ) : Fintype (HtVert t) := Fintype.ofEquiv _ (htVertEquiv t).symm

@[simp]
theorem card_htVert (t : ℕ) : Fintype.card (HtVert t) = t + 7 := by
  rw [Fintype.card_congr (htVertEquiv t), Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Underlying symmetric irreflexive adjacency relation of $H_t$. -/
def htAdj (t : ℕ) : HtVert t → HtVert t → Prop
  | .u i, .u j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  | .a1, .a2 | .a2, .a1 => True
  | .a2, .u i | .u i, .a2 | .a3, .u i | .u i, .a3 => i.1 = 0
  | .b1, .b2 | .b2, .b1 => True
  | .b2, .u i | .u i, .b2 | .b3, .u i | .u i, .b3 => i.1 = t
  | _, _ => False

/-- Decidable adjacency relation for `htAdj t`. -/
instance instDecidableRelHtAdj (t : ℕ) : DecidableRel (htAdj t) := fun x y ↦ by
  cases x <;> cases y <;> unfold htAdj <;> infer_instance

/-- The model tree $H_t$ ($t \in \mathbb{N}$). -/
def htGraph (t : ℕ) : SimpleGraph (HtVert t) where
  Adj := htAdj t
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp only [htAdj, or_comm] at h ⊢ <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp only [htAdj] at h; omega⟩

/-- Definitional expansion of `htGraph`. -/
theorem htGraph_def (t : ℕ) : (htGraph t).Adj = htAdj t := rfl

@[simp, grind =]
theorem htGraph_adj {t : ℕ} {x y : HtVert t} : (htGraph t).Adj x y ↔ htAdj t x y := Iff.rfl

/-- Decidable adjacency instance for `htGraph t`. -/
instance instDecidableRelHtGraphAdj (t : ℕ) : DecidableRel (htGraph t).Adj :=
  instDecidableRelHtAdj t

/-- Main-path coordinate along $a_1 - a_2 - u_0 - \dots - u_t - b_2 - b_1$ ($a_3 \mapsto 2$,
$b_3 \mapsto t + 2$). -/
def htProjMain {t : ℕ} : HtVert t → ℕ
  | .a1 => 0 | .a2 => 1 | .a3 => 2 | .u i => i.1 + 2 | .b3 => t + 2 | .b2 => t + 3 | .b1 => t + 4

/-- Pendant-leaf offset (`1` on $a_3, b_3$, `0` on the main path). -/
def htLeafOffset {t : ℕ} : HtVert t → ℕ | .a3 | .b3 => 1 | _ => 0

/-- Closed-form distance function on `HtVert t`. -/
def htDist {t : ℕ} (x y : HtVert t) : ℕ :=
  if x = y then 0 else htLeafOffset x + htLeafOffset y + ((htProjMain x : ℤ) - htProjMain y).natAbs

/-- Main-path parametrization `Fin (t + 5) → HtVert t`. -/
def htMainVert {t : ℕ} (j : Fin (t + 5)) : HtVert t :=
  if j.1 = 0 then .a1 else if j.1 = 1 then .a2
  else if h : j.1 ≤ t + 2 then .u ⟨j.1 - 2, by omega⟩
  else if j.1 = t + 3 then .b2 else .b1

@[simp]
private lemma htProjMain_htMainVert {t : ℕ} (j : Fin (t + 5)) :
    htProjMain (htMainVert j) = j.1 := by
  unfold htMainVert; split_ifs <;> (simp only [htProjMain]; omega)

@[simp]
private lemma htLeafOffset_htMainVert {t : ℕ} (j : Fin (t + 5)) :
    htLeafOffset (htMainVert j) = 0 := by unfold htMainVert; split_ifs <;> rfl

private lemma htMainVert_adj_succ {t : ℕ} (a : ℕ) (ha : a + 1 < t + 5) :
    (htGraph t).Adj (htMainVert ⟨a, by omega⟩) (htMainVert ⟨a + 1, ha⟩) := by
  rw [htGraph_adj]; unfold htMainVert; dsimp only; split_ifs <;> simp only [htAdj] <;> omega

private lemma htMainVert_walk_le {t : ℕ} (a b : ℕ) (ha : a < t + 5) (hb : b < t + 5) (hab : a ≤ b) :
    ∃ p : (htGraph t).Walk (htMainVert ⟨a, ha⟩) (htMainVert ⟨b, hb⟩), p.length = b - a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; induction d generalizing a with
  | zero => exact ⟨Walk.nil, by simp⟩
  | succ d ih =>
    obtain ⟨q, hq⟩ := ih (a + 1) (by omega) (by omega) (by omega)
    exact ⟨Walk.cons (htMainVert_adj_succ a (by omega))
      (q.copy rfl (congrArg htMainVert (Fin.ext (by dsimp; omega)))),
      by rw [Walk.length_cons, Walk.length_copy, hq]; omega⟩

private lemma htVert_eq_main_or_leaf {t : ℕ} (x : HtVert t) :
    x = .a3 ∨ x = .b3 ∨ ∃ hx : htProjMain x < t + 5, x = htMainVert ⟨htProjMain x, hx⟩ := by
  cases x with
  | a3 => exact Or.inl rfl
  | b3 => exact Or.inr (Or.inl rfl)
  | a1 | a2 | b2 | b1 =>
    exact Or.inr (Or.inr ⟨by simp [htProjMain], by simp [htProjMain, htMainVert]⟩)
  | u i =>
    refine Or.inr (Or.inr ⟨by simp [htProjMain]; omega, ?_⟩)
    unfold htProjMain htMainVert
    simp [show i.1 + 2 ≠ 1 by omega, show i.1 + 2 ≤ t + 2 by omega]

private lemma exists_walk_to_projMain {t : ℕ} (x : HtVert t) :
    ∃ (hx : htProjMain x < t + 5) (p : (htGraph t).Walk x (htMainVert ⟨htProjMain x, hx⟩)),
      p.length = htLeafOffset x := by
  rcases htVert_eq_main_or_leaf x with rfl | rfl | ⟨hx, heq⟩
  · exact ⟨by simp [htProjMain], (show (htGraph t).Adj .a3
      (htMainVert ⟨htProjMain (.a3 : HtVert t), by simp [htProjMain]⟩) by
        simp [htProjMain, htMainVert, htAdj]).toWalk, rfl⟩
  · exact ⟨by simp [htProjMain], (show (htGraph t).Adj .b3
      (htMainVert ⟨htProjMain (.b3 : HtVert t), by simp [htProjMain]⟩) by
        simp [htProjMain, htMainVert, show t + 2 ≠ 1 by omega, htAdj]).toWalk, rfl⟩
  · refine ⟨hx, Walk.nil.copy rfl heq, ?_⟩
    rw [Walk.length_copy, Walk.length_nil]; conv_rhs => rw [heq, htLeafOffset_htMainVert]

private lemma exists_walk_length_eq_htDist {t : ℕ} (x y : HtVert t) :
    ∃ p : (htGraph t).Walk x y, p.length = htDist x y := by
  by_cases hxy : x = y
  · subst hxy; exact ⟨Walk.nil, by simp [htDist]⟩
  · obtain ⟨hx, px, hpx⟩ := exists_walk_to_projMain x
    obtain ⟨hy, py, hpy⟩ := exists_walk_to_projMain y
    obtain ⟨pm, hpm⟩ : ∃ p : (htGraph t).Walk (htMainVert ⟨htProjMain x, hx⟩)
        (htMainVert ⟨htProjMain y, hy⟩), p.length = ((htProjMain x : ℤ) - htProjMain y).natAbs := by
      rcases le_total (htProjMain x) (htProjMain y) with hle | hge
      · obtain ⟨p, hp⟩ := htMainVert_walk_le _ _ hx hy hle; exact ⟨p, by omega⟩
      · obtain ⟨p, hp⟩ := htMainVert_walk_le _ _ hy hx hge
        exact ⟨p.reverse, by rw [Walk.length_reverse, hp]; omega⟩
    refine ⟨(px.append pm).append py.reverse, ?_⟩
    rw [Walk.length_append, Walk.length_append, Walk.length_reverse, hpx, hpm, hpy]
    simp only [htDist, hxy, ↓reduceIte]; omega

private lemma htDist_le_walk_length {t : ℕ} {x y : HtVert t} (p : (htGraph t).Walk x y) :
    htDist x y ≤ p.length := by
  have step : ∀ z u v : HtVert t, (htGraph t).Adj u v → htDist z v ≤ htDist z u + 1 := by
    intro z u v h; rw [htGraph_adj] at h
    cases z <;> cases u <;> cases v <;>
      simp only [htAdj, htDist, htLeafOffset, htProjMain] at h ⊢ <;>
      split_ifs at * <;> simp_all <;> omega
  have hcomm : ∀ u v : HtVert t, htDist u v = htDist v u := fun u v ↦ by
    simp only [htDist, eq_comm]; split_ifs <;> omega
  induction p with
  | nil => simp [htDist]
  | @cons a b c hadj _ ih =>
    have h1 := step c b a hadj.symm; rw [hcomm c b, hcomm c a] at h1
    simp only [Walk.length_cons]; omega

/-- Exact distance formula `(htGraph t).dist x y = htDist x y` on $H_t$. -/
theorem htGraph_dist_eq {t : ℕ} (x y : HtVert t) : (htGraph t).dist x y = htDist x y := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := exists_walk_length_eq_htDist x y; exact hp ▸ (htGraph t).dist_le p
  · obtain ⟨w, _⟩ := exists_walk_length_eq_htDist x y
    obtain ⟨q, hq⟩ := Reachable.exists_walk_length_eq_dist ⟨w⟩
    exact hq ▸ htDist_le_walk_length q

/-- The graph $H_t$ is connected for every $t \in \mathbb{N}$. -/
theorem htGraph_connected (t : ℕ) : (htGraph t).Connected := by
  let _ : Nonempty (HtVert t) := ⟨.a1⟩
  exact ⟨fun x y ↦ let ⟨p, _⟩ := exists_walk_length_eq_htDist x y; ⟨p⟩⟩

/-- The graph $H_t$ is a tree for every $t \in \mathbb{N}$. -/
theorem htGraph_isTree (t : ℕ) : (htGraph t).IsTree := by
  refine ⟨htGraph_connected t,
    isAcyclic_of_forall_adj_le_eq (htDist .a1) fun v u w huv hvw hle_u hle_w ↦ ?_⟩
  rw [htGraph_adj] at huv hvw
  cases v <;> cases u <;> cases w <;>
    simp only [htAdj, htDist, htLeafOffset, htProjMain] at huv hvw hle_u hle_w ⊢ <;> split_ifs at *
  all_goals try contradiction
  all_goals try omega
  all_goals exact congrArg HtVert.u (Fin.ext (by omega))

@[simp]
theorem htGraph_dist_a1_b1 (t : ℕ) : (htGraph t).dist .a1 .b1 = t + 4 := by
  rw [htGraph_dist_eq]; simp only [htDist, htLeafOffset, htProjMain]; split_ifs <;> omega

private lemma reachable_htMainVert_mod_three {t : ℕ} :
    ∀ j : ℕ, (hj : j < t + 5) → ((htGraph t).distGraph 3).Reachable
      (htMainVert ⟨j, hj⟩) (htMainVert ⟨j % 3, by omega⟩) := by
  intro j; induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj; by_cases hj3 : j < 3
    · rw [(Fin.ext (Nat.mod_eq_of_lt hj3) : (⟨j % 3, by omega⟩ : Fin (t + 5)) = ⟨j, hj⟩)]
    · have hadj : ((htGraph t).distGraph 3).Adj (htMainVert ⟨j, hj⟩)
          (htMainVert ⟨j - 3, by omega⟩) := by
        rw [(htGraph_connected t).distGraph_adj_iff_of_pos (by omega), htGraph_dist_eq]
        have hne : htMainVert (⟨j, hj⟩ : Fin (t + 5)) ≠ htMainVert ⟨j - 3, by omega⟩ := fun h ↦ by
          have := congrArg htProjMain h; simp only [htProjMain_htMainVert] at this; omega
        simp only [htDist, hne, ↓reduceIte, htLeafOffset_htMainVert, htProjMain_htMainVert]; omega
      have hmod : (j - 3) % 3 = j % 3 := by
        conv_rhs => rw [show j = (j - 3) + 3 by omega, Nat.add_mod_right]
      have hrec := ih (j - 3) (by omega) (by omega)
      rw [(Fin.ext hmod : (⟨(j - 3) % 3, by omega⟩ : Fin (t + 5)) = ⟨j % 3, by omega⟩)] at hrec
      exact hadj.reachable.trans hrec

/-- If $\gcd(t, 3) = 1$ (equivalently $3 \nmid t$), then $D_3(H_t)$ is connected. -/
theorem distGraph_three_htGraph_connected {t : ℕ} (ht : Nat.gcd t 3 = 1) :
    ((htGraph t).distGraph 3).Connected := by
  let _ : Nonempty (HtVert t) := ⟨.a1⟩
  have hmod : t % 3 = 1 ∨ t % 3 = 2 := by
    have hndvd : ¬ 3 ∣ t := fun hdvd ↦ by rw [Nat.gcd_eq_right hdvd] at ht; omega
    omega
  let m : Fin (t + 5) → HtVert t := htMainVert
  have hadj_leaf : ∀ (x : HtVert t) (j : ℕ) (hj : j < t + 5),
      htLeafOffset x = 1 → ((htProjMain x : ℤ) - j).natAbs = 2 →
      ((htGraph t).distGraph 3).Adj x (m ⟨j, hj⟩) := fun x j hj hoff hdiff ↦ by
    rw [(htGraph_connected t).distGraph_adj_iff_of_pos (by omega), htGraph_dist_eq]
    have hne : x ≠ m ⟨j, hj⟩ := fun h ↦ by
      have := congrArg htLeafOffset h; simp [m, hoff, htLeafOffset_htMainVert] at this
    simp [htDist, hne, m, hoff, hdiff]
  have hr_0_a3 := (hadj_leaf .a3 0 (by omega) rfl (by simp [htProjMain])).symm.reachable
  have hr_0_1 :=
    (hr_0_a3.trans (hadj_leaf .a3 4 (by omega) rfl (by simp [htProjMain])).reachable).trans
      (reachable_htMainVert_mod_three 4 (by omega))
  have hadj_b3_t := hadj_leaf .b3 t (by omega) rfl (by simp only [htProjMain]; omega)
  have hadj_b3_t4 := hadj_leaf .b3 (t + 4) (by omega) rfl (by simp only [htProjMain]; omega)
  have hr_0_b3_and_2 : ((htGraph t).distGraph 3).Reachable (m ⟨0, by omega⟩) .b3 ∧
      ((htGraph t).distGraph 3).Reachable (m ⟨0, by omega⟩) (m ⟨2, by omega⟩) := by
    rcases hmod with ht1 | ht2
    · have hrt : ((htGraph t).distGraph 3).Reachable (m ⟨t, by omega⟩) (m ⟨1, by omega⟩) := by
        simpa [m, ht1] using reachable_htMainVert_mod_three t (by omega)
      have hrt4 : ((htGraph t).distGraph 3).Reachable (m ⟨t + 4, by omega⟩) (m ⟨2, by omega⟩) := by
        simpa [m, show (t + 4) % 3 = 2 by omega] using
          reachable_htMainVert_mod_three (t + 4) (by omega)
      have hb3 := (hr_0_1.trans hrt.symm).trans hadj_b3_t.symm.reachable
      exact ⟨hb3, (hb3.trans hadj_b3_t4.reachable).trans hrt4⟩
    · have hrt : ((htGraph t).distGraph 3).Reachable (m ⟨t, by omega⟩) (m ⟨2, by omega⟩) := by
        simpa [m, ht2] using reachable_htMainVert_mod_three t (by omega)
      have hrt4 : ((htGraph t).distGraph 3).Reachable (m ⟨t + 4, by omega⟩) (m ⟨0, by omega⟩) := by
        simpa [m, show (t + 4) % 3 = 0 by omega] using
          reachable_htMainVert_mod_three (t + 4) (by omega)
      have hb3 := hrt4.symm.trans hadj_b3_t4.symm.reachable
      exact ⟨hb3, (hb3.trans hadj_b3_t.reachable).trans hrt⟩
  have hall : ∀ x : HtVert t, ((htGraph t).distGraph 3).Reachable (m ⟨0, by omega⟩) x := fun x ↦ by
    rcases htVert_eq_main_or_leaf x with rfl | rfl | ⟨hx, heq⟩
    · exact hr_0_a3
    · exact hr_0_b3_and_2.1
    · rw [heq]; have hrm := (reachable_htMainVert_mod_three (htProjMain x) hx).symm
      rcases (by omega : htProjMain x % 3 = 0 ∨ htProjMain x % 3 = 1 ∨ htProjMain x % 3 = 2)
        with h0 | h1 | h2
      · simpa [m, h0] using hrm
      · exact hr_0_1.trans (by simpa [m, h1] using hrm)
      · exact hr_0_b3_and_2.2.trans (by simpa [m, h2] using hrm)
  exact ⟨fun x y ↦ (hall x).symm.trans (hall y)⟩

/-- Whenever $3 \mid t$, $D_3(H_t)$ is disconnected (disproving $\gcd(t, 3) \ne 1$ on $t = 3$). -/
theorem not_connected_distGraph_three_htGraph_of_dvd {t : ℕ} (ht : 3 ∣ t) :
    ¬((htGraph t).distGraph 3).Connected := by
  intro hConn; let inv : HtVert t → Prop := fun x ↦ htLeafOffset x = 0 ∧ htProjMain x % 3 = 2
  have hstep : ∀ x y : HtVert t, ((htGraph t).distGraph 3).Adj x y → inv x → inv y := by
    intro x y hadj ⟨hx0, hxm⟩
    rw [(htGraph_connected t).distGraph_adj_iff_of_pos (by omega), htGraph_dist_eq] at hadj
    have htmod : t % 3 = 0 := Nat.mod_eq_zero_of_dvd ht
    have hne : x ≠ y := by rintro rfl; simp [htDist] at hadj
    simp only [htDist, hne, ↓reduceIte, hx0, zero_add] at hadj
    have habs2 : ∀ a b : ℕ, ((a : ℤ) - b).natAbs = 2 → a % 3 = 2 → b % 3 ≠ 2 := by omega
    have habs3 : ∀ a b : ℕ, ((a : ℤ) - b).natAbs = 3 → a % 3 = 2 → b % 3 = 2 := by omega
    cases y with
    | a3 =>
      simp only [htLeafOffset, htProjMain] at hadj
      exact False.elim (habs2 _ 2 (Nat.add_left_cancel (hadj : 1 + _ = 1 + 2)) hxm (by omega))
    | b3 =>
      simp only [htLeafOffset, htProjMain] at hadj
      exact False.elim (habs2 _ (t + 2) (Nat.add_left_cancel (hadj : 1 + _ = 1 + 2)) hxm
        (by omega))
    | a1 | a2 | b2 | b1 | u _ =>
      refine ⟨rfl, habs3 _ _ ?_ hxm⟩; simpa only [htLeafOffset, zero_add] using hadj
  have hwalk : ∀ {x y : HtVert t}, ((htGraph t).distGraph 3).Walk x y → inv x → inv y := by
    intro x y p; induction p with
    | nil => exact id | @cons a b _ hadj _ ih => exact fun ha ↦ ih (hstep a b hadj ha)
  obtain ⟨p⟩ := hConn (.u ⟨0, by omega⟩) .a1; have ha1 := hwalk p ⟨rfl, rfl⟩
  simp [inv, htProjMain] at ha1

/-- Complete characterization: $D_3(H_t)$ is connected if and only if $\gcd(t, 3) = 1$. -/
theorem distGraph_three_htGraph_connected_iff {t : ℕ} :
    ((htGraph t).distGraph 3).Connected ↔ Nat.gcd t 3 = 1 := by
  refine ⟨fun h ↦ ?_, distGraph_three_htGraph_connected⟩; by_contra hne
  have hle : Nat.gcd t 3 ∣ 3 := Nat.gcd_dvd_right t 3
  have hpos : 0 < Nat.gcd t 3 := Nat.gcd_pos_of_pos_right t (by omega)
  have hbound : Nat.gcd t 3 ≤ 3 := Nat.le_of_dvd (by omega) hle
  have h3 : Nat.gcd t 3 = 3 := by
    rcases (by omega : Nat.gcd t 3 = 1 ∨ Nat.gcd t 3 = 2 ∨ Nat.gcd t 3 = 3) with h1 | h2 | h3
    · exact False.elim (hne h1)
    · rw [h2] at hle; omega
    · exact h3
  exact not_connected_distGraph_three_htGraph_of_dvd (h3 ▸ Nat.gcd_dvd_left t 3) h

end HtGraph

/-! ### 5. Generalized Double Stars and Inner Nodes -/

section GeneralizedDoubleStarAndInnerNodes

/-- Vertex type of $\mathrm{GDS}(l, m, n)$ with spine `Fin (l + 1)` and pendant leaves. -/
inductive GDSVert (l m n : ℕ) : Type
  | spine (i : Fin (l + 1)) | leftLeaf (a : Fin m) | rightLeaf (b : Fin n)
  deriving DecidableEq

/-- Canonical equivalence `GDSVert l m n ≃ Fin (l + 1) ⊕ Fin m ⊕ Fin n`. -/
def gdsVertEquiv (l m n : ℕ) : GDSVert l m n ≃ Fin (l + 1) ⊕ Fin m ⊕ Fin n where
  toFun | .spine i => .inl i | .leftLeaf a => .inr (.inl a) | .rightLeaf b => .inr (.inr b)
  invFun | .inl i => .spine i | .inr (.inl a) => .leftLeaf a | .inr (.inr b) => .rightLeaf b
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with i | (a | b) <;> rfl

/-- Finite type instance on `GDSVert l m n`. -/
instance instFintypeGDSVert (l m n : ℕ) : Fintype (GDSVert l m n) :=
  Fintype.ofEquiv _ (gdsVertEquiv l m n).symm

@[simp]
theorem card_gdsVert (l m n : ℕ) : Fintype.card (GDSVert l m n) = l + 1 + m + n := by
  rw [Fintype.card_congr (gdsVertEquiv l m n), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega

/-- Underlying adjacency relation of $\mathrm{GDS}(l, m, n)$. -/
def gdsAdj (l m n : ℕ) : GDSVert l m n → GDSVert l m n → Prop
  | .spine i, .spine j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  | .leftLeaf _, .spine i | .spine i, .leftLeaf _ => i.1 = 0
  | .rightLeaf _, .spine i | .spine i, .rightLeaf _ => i.1 = l
  | _, _ => False

/-- Decidable adjacency relation for `gdsAdj l m n`. -/
instance instDecidableRelGDSAdj (l m n : ℕ) : DecidableRel (gdsAdj l m n) := fun x y ↦ by
  cases x <;> cases y <;> unfold gdsAdj <;> infer_instance

/-- Generalized double star $\mathrm{GDS}(l, m, n)$ joining centers of $K_{1,m}$ and $K_{1,n}$
by a spine path of length $l$. -/
def generalizedDoubleStar (l m n : ℕ) : SimpleGraph (GDSVert l m n) where
  Adj := gdsAdj l m n
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp only [gdsAdj, or_comm] at h ⊢ <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp only [gdsAdj] at h; omega⟩

/-- Definitional expansion of `generalizedDoubleStar`. -/
theorem generalizedDoubleStar_def (l m n : ℕ) :
    (generalizedDoubleStar l m n).Adj = gdsAdj l m n := rfl

@[simp, grind =]
theorem generalizedDoubleStar_adj {l m n : ℕ} {x y : GDSVert l m n} :
    (generalizedDoubleStar l m n).Adj x y ↔ gdsAdj l m n x y := Iff.rfl

/-- Decidable adjacency instance for `generalizedDoubleStar l m n`. -/
instance instDecidableRelGeneralizedDoubleStarAdj (l m n : ℕ) :
    DecidableRel (generalizedDoubleStar l m n).Adj := instDecidableRelGDSAdj l m n

private def gdsHeight {l m n : ℕ} : GDSVert l m n → ℕ
  | .spine i => i.1 | .leftLeaf _ => 1 | .rightLeaf _ => l + 1

private lemma gds_walk_from_zero {l m n : ℕ} : ∀ k : ℕ, (hk : k < l + 1) →
    (generalizedDoubleStar l m n).Reachable (.spine ⟨0, by omega⟩) (.spine ⟨k, hk⟩)
  | 0, _ => Reachable.refl _
  | k + 1, hk => (gds_walk_from_zero k (by omega)).trans
      (show (generalizedDoubleStar l m n).Adj (.spine ⟨k, by omega⟩) (.spine ⟨k + 1, hk⟩) by
        simp [gdsAdj]).reachable

/-- The generalized double star $\mathrm{GDS}(l, m, n)$ is a tree for all $l, m, n$. -/
theorem generalizedDoubleStar_isTree (l m n : ℕ) : (generalizedDoubleStar l m n).IsTree := by
  let _ : Nonempty (GDSVert l m n) := ⟨.spine ⟨0, by omega⟩⟩
  have hr : ∀ x : GDSVert l m n,
      (generalizedDoubleStar l m n).Reachable (.spine ⟨0, by omega⟩) x := fun x ↦ by
    cases x with
    | spine i => exact gds_walk_from_zero i.1 i.2
    | leftLeaf a =>
      exact (show (generalizedDoubleStar l m n).Adj (.spine ⟨0, by omega⟩) (.leftLeaf a) by
        simp [gdsAdj]).reachable
    | rightLeaf b =>
      exact (gds_walk_from_zero l (by omega)).trans
        (show (generalizedDoubleStar l m n).Adj (.spine ⟨l, by omega⟩) (.rightLeaf b) by
          simp [gdsAdj]).reachable
  refine ⟨⟨fun x y ↦ (hr x).symm.trans (hr y)⟩,
    isAcyclic_of_forall_adj_le_eq gdsHeight fun v u w huv hvw hle_u hle_w ↦ ?_⟩
  rw [generalizedDoubleStar_adj] at huv hvw
  cases v <;> cases u <;> cases w <;>
    simp only [gdsAdj, gdsHeight] at huv hvw hle_u hle_w ⊢ <;> try omega
  all_goals exact congrArg GDSVert.spine (Fin.ext (by omega))

/-- Vertex `u` is an *inner node* if it has $\ge 3$ neighbors, $\ge 2$ of which have another
neighbor distinct from `u`. -/
def IsInnerNode {V : Type*} (G : SimpleGraph V) (u : V) : Prop :=
  (∃ v₁ v₂ v₃ : V, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧ G.Adj u v₁ ∧ G.Adj u v₂ ∧ G.Adj u v₃) ∧
  (∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj u w₁ ∧ G.Adj u w₂ ∧
    (∃ z₁ : V, z₁ ≠ u ∧ G.Adj w₁ z₁) ∧ (∃ z₂ : V, z₂ ≠ u ∧ G.Adj w₂ z₂))

@[simp, grind =]
theorem isInnerNode_def {V : Type*} (G : SimpleGraph V) (u : V) :
    IsInnerNode G u ↔
      (∃ v₁ v₂ v₃ : V, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧ G.Adj u v₁ ∧ G.Adj u v₂ ∧ G.Adj u v₃) ∧
      (∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj u w₁ ∧ G.Adj u w₂ ∧
        (∃ z₁ : V, z₁ ≠ u ∧ G.Adj w₁ z₁) ∧ (∃ z₂ : V, z₂ ≠ u ∧ G.Adj w₂ z₂)) := Iff.rfl

/-- Degree characterization `3 ≤ G.degree u ∧ 2 ≤ #{w ∈ N(u) | 2 ≤ deg(w)}` on finite graphs. -/
theorem isInnerNode_iff_degree {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} : IsInnerNode G u ↔
      3 ≤ G.degree u ∧ 2 ≤ ((G.neighborFinset u).filter fun w ↦ 2 ≤ G.degree w).card := by
  classical
  have hdeg2 : ∀ w : V, G.Adj u w → (2 ≤ G.degree w ↔ ∃ z : V, z ≠ u ∧ G.Adj w z) := by
    intro w huw; rw [← card_neighborFinset_eq_degree]
    refine ⟨fun _ ↦ ?_, fun ⟨z, hzu, hwz⟩ ↦ ?_⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset w).card)
      by_cases hau : a = u
      · exact ⟨b, fun hbu ↦ hab (hau.trans hbu.symm), (mem_neighborFinset G w b).mp hb⟩
      · exact ⟨a, hau, (mem_neighborFinset G w a).mp ha⟩
    · have hsub : ({u, z} : Finset V) ⊆ G.neighborFinset w := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with hxu | hxz
        · exact hxu ▸ (mem_neighborFinset G w u).mpr huw.symm
        · exact (mem_neighborFinset G w x).mpr (Finset.mem_singleton.mp hxz ▸ hwz)
      simpa only [Finset.card_pair hzu.symm] using Finset.card_le_card hsub
  rw [isInnerNode_def]; refine and_congr ?_ ?_
  · rw [← card_neighborFinset_eq_degree,
      show (3 ≤ (G.neighborFinset u).card) ↔ 2 < (G.neighborFinset u).card by omega,
      Finset.two_lt_card_iff]
    exact ⟨fun ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ ↦
        ⟨a, b, c, (mem_neighborFinset G u a).mpr ha, (mem_neighborFinset G u b).mpr hb,
          (mem_neighborFinset G u c).mpr hc, hab, hac, hbc⟩,
      fun ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ ↦
        ⟨a, b, c, hab, hac, hbc, (mem_neighborFinset G u a).mp ha,
          (mem_neighborFinset G u b).mp hb, (mem_neighborFinset G u c).mp hc⟩⟩
  · rw [show (2 ≤ ((G.neighborFinset u).filter fun w ↦ 2 ≤ G.degree w).card) ↔
        1 < ((G.neighborFinset u).filter fun w ↦ 2 ≤ G.degree w).card by omega,
      Finset.one_lt_card_iff]
    refine ⟨fun ⟨w₁, w₂, hne, huw₁, huw₂, hz₁, hz₂⟩ ↦ ⟨w₁, w₂,
        Finset.mem_filter.mpr ⟨(mem_neighborFinset G u w₁).mpr huw₁, (hdeg2 w₁ huw₁).mpr hz₁⟩,
        Finset.mem_filter.mpr ⟨(mem_neighborFinset G u w₂).mpr huw₂, (hdeg2 w₂ huw₂).mpr hz₂⟩,
        hne⟩, fun ⟨w₁, w₂, hw₁, hw₂, hne⟩ ↦ ?_⟩
    obtain ⟨hm₁, hd₁⟩ := Finset.mem_filter.mp hw₁; obtain ⟨hm₂, hd₂⟩ := Finset.mem_filter.mp hw₂
    have ha₁ := (mem_neighborFinset G u w₁).mp hm₁; have ha₂ := (mem_neighborFinset G u w₂).mp hm₂
    exact ⟨w₁, w₂, hne, ha₁, ha₂, (hdeg2 w₁ ha₁).mp hd₁, (hdeg2 w₂ ha₂).mp hd₂⟩

/-- Graph copies push inner nodes forward. -/
theorem isInnerNode_of_copy {W V : Type*} {P : SimpleGraph W} {G : SimpleGraph V}
    (f : Copy P G) {u : W} (hu : IsInnerNode P u) : IsInnerNode G (f u) := by
  obtain ⟨⟨v₁, v₂, v₃, h12, h13, h23, ha1, ha2, ha3⟩,
    ⟨w₁, w₂, hw12, hwa1, hwa2, ⟨z₁, hz1, hza1⟩, ⟨z₂, hz2, hza2⟩⟩⟩ := hu
  exact ⟨⟨f v₁, f v₂, f v₃, f.injective.ne h12, f.injective.ne h13, f.injective.ne h23,
    f.toHom.map_adj ha1, f.toHom.map_adj ha2, f.toHom.map_adj ha3⟩,
    ⟨f w₁, f w₂, f.injective.ne hw12, f.toHom.map_adj hwa1, f.toHom.map_adj hwa2,
      ⟨f z₁, f.injective.ne hz1, f.toHom.map_adj hza1⟩,
      ⟨f z₂, f.injective.ne hz2, f.toHom.map_adj hza2⟩⟩⟩

/-- Graph isomorphisms preserve inner nodes. -/
theorem isInnerNode_map_iso_iff {W V : Type*} {P : SimpleGraph W} {G : SimpleGraph V}
    (e : P ≃g G) {u : W} : IsInnerNode G (e u) ↔ IsInnerNode P u :=
  ⟨fun h ↦ by simpa using isInnerNode_of_copy e.symm.toCopy h, isInnerNode_of_copy e.toCopy⟩

/-- The generalized double star $\mathrm{GDS}(l, m, n)$ has no inner nodes for any $l, m, n$. -/
theorem not_isInnerNode_generalizedDoubleStar (l m n : ℕ) (u : GDSVert l m n) :
    ¬IsInnerNode (generalizedDoubleStar l m n) u := by
  rintro ⟨⟨v₁, v₂, v₃, h12, h13, h23, ha1, ha2, ha3⟩,
    ⟨w₁, w₂, hw12, hwa1, hwa2, ⟨z₁, hz1, hza1⟩, ⟨z₂, hz2, hza2⟩⟩⟩
  rw [generalizedDoubleStar_adj] at ha1 ha2 ha3 hwa1 hwa2 hza1 hza2
  cases u with
  | leftLeaf _ | rightLeaf _ =>
    cases v₁ <;> cases v₂ <;> simp only [gdsAdj] at ha1 ha2
    exact h12 (congrArg GDSVert.spine (Fin.ext (ha1.trans ha2.symm)))
  | spine i =>
    have hw_spine : ∀ w z : GDSVert l m n, gdsAdj l m n (.spine i) w → z ≠ .spine i →
        gdsAdj l m n w z → ∃ j : Fin (l + 1), w = .spine j ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
      intro w z huw hzu hwz; cases w with
      | spine j => exact ⟨j, rfl, huw⟩
      | leftLeaf _ | rightLeaf _ =>
        cases z <;> simp only [gdsAdj] at huw hwz
        exact False.elim (hzu (congrArg GDSVert.spine (Fin.ext (hwz.trans huw.symm))))
    obtain ⟨j₁, rfl, hj₁⟩ := hw_spine w₁ z₁ hwa1 hz1 hza1
    obtain ⟨j₂, rfl, hj₂⟩ := hw_spine w₂ z₂ hwa2 hz2 hza2
    have hi_mid : 0 < i.1 ∧ i.1 < l := by
      have : j₁.1 ≠ j₂.1 := fun h ↦ hw12 (congrArg GDSVert.spine (Fin.ext h)); omega
    have hv_spine : ∀ v : GDSVert l m n, gdsAdj l m n (.spine i) v →
        ∃ k : Fin (l + 1), v = .spine k ∧ (i.1 + 1 = k.1 ∨ k.1 + 1 = i.1) := by
      intro v hv; cases v <;> simp only [gdsAdj] at hv
      · exact ⟨_, rfl, hv⟩
      all_goals omega
    obtain ⟨k₁, rfl, hk₁⟩ := hv_spine v₁ ha1; obtain ⟨k₂, rfl, hk₂⟩ := hv_spine v₂ ha2
    obtain ⟨k₃, rfl, hk₃⟩ := hv_spine v₃ ha3
    have : k₁.1 ≠ k₂.1 := fun h ↦ h12 (congrArg GDSVert.spine (Fin.ext h))
    have : k₁.1 ≠ k₃.1 := fun h ↦ h13 (congrArg GDSVert.spine (Fin.ext h))
    have : k₂.1 ≠ k₃.1 := fun h ↦ h23 (congrArg GDSVert.spine (Fin.ext h))
    omega

/-- Branch extraction at an inner node avoiding a forbidden neighbor `p`. -/
theorem IsInnerNode.exists_branches_ne {V : Type*} {G : SimpleGraph V} {u : V}
    (hu : IsInnerNode G u) (p : V) :
    ∃ w z v : V, w ≠ p ∧ v ≠ p ∧ v ≠ w ∧ G.Adj u w ∧ G.Adj u v ∧ z ≠ u ∧ G.Adj w z := by
  classical
  obtain ⟨⟨v₁, v₂, v₃, h12, h13, h23, ha1, ha2, ha3⟩,
    ⟨w₁, w₂, hw12, hwa1, hwa2, ⟨z₁, hz1, hza1⟩, ⟨z₂, hz2, hza2⟩⟩⟩ := hu
  obtain ⟨w, z, hwp, huw, hzu, hwz⟩ : ∃ w z : V, w ≠ p ∧ G.Adj u w ∧ z ≠ u ∧ G.Adj w z := by
    by_cases h1 : w₁ = p
    · exact ⟨w₂, z₂, fun h2 ↦ hw12 (h1.trans h2.symm), hwa2, hz2, hza2⟩
    · exact ⟨w₁, z₁, h1, hwa1, hz1, hza1⟩
  by_cases hv1 : v₁ ≠ p ∧ v₁ ≠ w; · exact ⟨w, z, v₁, hwp, hv1.1, hv1.2, huw, ha1, hzu, hwz⟩
  · by_cases hv2 : v₂ ≠ p ∧ v₂ ≠ w; · exact ⟨w, z, v₂, hwp, hv2.1, hv2.2, huw, ha2, hzu, hwz⟩
    · rw [not_and_or, not_ne_iff, not_ne_iff] at hv1 hv2
      refine ⟨w, z, v₃, hwp, fun h3p ↦ ?_, fun h3w ↦ ?_, huw, ha3, hzu, hwz⟩
      · rcases hv1 with h1p | h1w
        · exact h13 (h1p.trans h3p.symm)
        · rcases hv2 with h2p | h2w
          · exact h23 (h2p.trans h3p.symm)
          · exact h12 (h1w.trans h2w.symm)
      · rcases hv1 with h1p | h1w
        · rcases hv2 with h2p | h2w
          · exact h12 (h1p.trans h2p.symm)
          · exact h23 (h2w.trans h3w.symm)
        · exact h13 (h1w.trans h3w.symm)

private def htEmbedIdx (t : ℕ) : HtVert t → ℕ
  | .a3 => 0 | .b3 => 1 | .a1 => 2 | .a2 => 3 | .u i => i.1 + 4 | .b2 => t + 5 | .b1 => t + 6

private lemma htEmbedIdx_injective (t : ℕ) : Function.Injective (htEmbedIdx t) := by
  intro x y h; cases x <;> cases y <;> simp only [htEmbedIdx] at h <;> try rfl
  · exact congrArg HtVert.u (Fin.ext (by omega))
  all_goals omega

private lemma extend_path_nodup {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b x b2 b1 : V} {q : G.Walk a b} (hq : q.IsPath) (hnnil : ¬q.Nil)
    (hx : G.Adj a x) (hx_ne : x ≠ q.snd) (hb2 : G.Adj b b2) (hb2_ne : b2 ≠ q.penultimate)
    (hb1 : G.Adj b2 b1) (hb1_ne : b1 ≠ b) :
    (x :: (q.support ++ [b2, b1])).Nodup ∧ b2 ∉ (Walk.cons hx.symm q).support := by
  have h1 : (Walk.cons hx.symm q).IsPath := hq.cons fun hm ↦ hx_ne (hG.eq_snd_of_adj_start hq hx hm)
  have hpen1 : (Walk.cons hx.symm q).penultimate = q.penultimate :=
    Walk.penultimate_cons_of_not_nil hx.symm q hnnil
  have hb2_not : b2 ∉ (Walk.cons hx.symm q).support := fun hm ↦
    hb2_ne ((hG.eq_penultimate_of_adj_end h1 hb2 hm).trans hpen1)
  have h2 := h1.concat hb2_not hb2
  have hpen2 : ((Walk.cons hx.symm q).concat hb2).penultimate = b := by
    rw [← Walk.snd_reverse, Walk.reverse_concat, Walk.snd_cons]
  have hb1_not : b1 ∉ ((Walk.cons hx.symm q).concat hb2).support := fun hm ↦
    hb1_ne ((hG.eq_penultimate_of_adj_end h2 hb1 hm).trans hpen2)
  refine ⟨?_, hb2_not⟩
  simpa only [Walk.support_concat, Walk.support_cons, List.cons_append, List.append_assoc,
    List.singleton_append, List.nil_append] using (h2.concat hb1_not hb1).support_nodup

/-- Induced isometric embedding of $H_t$ between inner nodes `a, b` joined by path `q`. -/
theorem exists_htGraph_embedding_of_isPath {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {a b : V} (ha : IsInnerNode G a) (hb : IsInnerNode G b)
    {t : ℕ} (ht : 1 ≤ t) (q : G.Walk a b) (hq : q.IsPath) (hqlen : q.length = t) :
    ∃ f : htGraph t ↪g G, f (.u ⟨0, by omega⟩) = a ∧ f (.u ⟨t, by omega⟩) = b := by
  have hnnil : ¬q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  obtain ⟨a2, a1, a3, ha2_ne, ha3_ne, ha32, ha2, ha3, ha1_ne, ha1⟩ := ha.exists_branches_ne q.snd
  obtain ⟨b2, b1, b3, hb2_ne, hb3_ne, hb32, hb2, hb3, hb1_ne, hb1⟩ :=
    hb.exists_branches_ne q.penultimate
  have hq₁ : (Walk.cons ha2.symm q).IsPath :=
    hq.cons fun hm ↦ ha2_ne (hG.eq_snd_of_adj_start hq ha2 hm)
  obtain ⟨hnodup_main, hb2_supp₂⟩ := extend_path_nodup hG hq₁ (by simp) ha1
    (by simp [ha1_ne]) hb2 (by rw [Walk.penultimate_cons_of_not_nil ha2.symm q hnnil]; exact hb2_ne)
    hb1 hb1_ne
  obtain ⟨hnodup_a3, _⟩ := extend_path_nodup hG hq hnnil ha3 ha3_ne hb2 hb2_ne hb1 hb1_ne
  have hb3_supp₂ : b3 ∉ (Walk.cons ha1.symm (Walk.cons ha2.symm q)).support := fun hm ↦
    hb3_ne ((hG.eq_penultimate_of_adj_end (hq₁.cons fun hm' ↦ ha1_ne
      ((hG.eq_snd_of_adj_start hq₁ ha1 hm').trans (Walk.snd_cons q ha2.symm))) hb3 hm).trans
      ((Walk.penultimate_cons_of_not_nil ha1.symm _ (by simp)).trans
      (Walk.penultimate_cons_of_not_nil ha2.symm q hnnil)))
  have hb3_r₁ : b3 ∉ (Walk.cons ha3.symm q).support := fun hm ↦
    hb3_ne ((hG.eq_penultimate_of_adj_end (hq.cons fun hm' ↦ ha3_ne
      (hG.eq_snd_of_adj_start hq ha3 hm')) hb3 hm).trans
      (Walk.penultimate_cons_of_not_nil ha3.symm q hnnil))
  have no_tri : ∀ {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z),
      z ≠ x → False := fun hxy hyz hxz hzx ↦ by
    have hp1 : (Walk.cons hxy (Walk.cons hyz Walk.nil)).IsPath :=
      (Walk.cons_isPath_iff _ _).mpr ⟨hyz.isPath_toWalk, by simp [hxy.ne, hzx.symm]⟩
    have heq := Subtype.mk.inj ((hG.subsingleton_path _ _).elim ⟨_, hp1⟩ ⟨_, hxz.isPath_toWalk⟩)
    have := congrArg Walk.length heq; simp at this
  have ha3_ne_a1 : a3 ≠ a1 := fun h ↦ no_tri ha2 ha1 (h ▸ ha3) ha1_ne
  have hb3_ne_b1 : b3 ≠ b1 := fun h ↦ no_tri hb2 hb1 (h ▸ hb3) hb1_ne
  let L : List V := a3 :: b3 :: a1 :: a2 :: (q.support ++ [b2, b1])
  have hL_nodup : L.Nodup := by
    simp only [Walk.support_cons, List.mem_cons, not_or] at hb3_supp₂ hb3_r₁
    have hb3_not : b3 ∉ a1 :: a2 :: (q.support ++ [b2, b1]) := by
      simp [hb3_supp₂.1, hb3_supp₂.2.1, hb3_supp₂.2.2, hb32, hb3_ne_b1]
    have ha3_not : a3 ∉ b3 :: a1 :: a2 :: (q.support ++ [b2, b1]) := by
      simp [Ne.symm hb3_r₁.1, ha3_ne_a1, ha32, (List.nodup_cons.mp hnodup_a3).1]
    exact List.nodup_cons.mpr ⟨ha3_not, List.nodup_cons.mpr ⟨hb3_not, hnodup_main⟩⟩
  have hL_len : L.length = t + 7 := by simp [L, Walk.length_support, hqlen]
  have hlt : ∀ x : HtVert t, htEmbedIdx t x < L.length := fun x ↦ by
    cases x <;> simp only [htEmbedIdx, hL_len] <;> omega
  let fFun : HtVert t → V
    | .u i => q.getVert i.1 | .a1 => a1 | .a2 => a2 | .a3 => a3
    | .b1 => b1 | .b2 => b2 | .b3 => b3
  have hf_eq : ∀ x : HtVert t, fFun x = L.get ⟨htEmbedIdx t x, hlt x⟩ := fun x ↦ by
    have hqs_len : q.support.length = t + 1 := by rw [Walk.length_support, hqlen]
    have hqsb : (q.support ++ [b2, b1]).length = t + 3 := by simp [hqs_len]
    cases x with
    | a3 | b3 | a1 | a2 => rfl
    | u i =>
      simp only [fFun, htEmbedIdx, List.get_eq_getElem, L, List.getElem_cons_succ]
      rw [List.getElem_append_left (by omega), q.support_getElem_eq_getVert]
    | b2 =>
      simp only [fFun, htEmbedIdx, List.get_eq_getElem, L]
      change b2 = (q.support ++ [b2, b1])[t + 1]'(by omega)
      rw [List.getElem_append_right (by omega)]; simp [hqs_len]
    | b1 =>
      simp only [fFun, htEmbedIdx, List.get_eq_getElem, L]
      change b1 = (q.support ++ [b2, b1])[t + 2]'(by omega)
      rw [List.getElem_append_right (by omega)]; simp [hqs_len]
  have hinj : Function.Injective fFun := fun x y hxy ↦ htEmbedIdx_injective t <| Fin.mk.inj <|
    (List.nodup_iff_injective_get.mp hL_nodup) ((hf_eq x).symm.trans (hxy.trans (hf_eq y)))
  have hhom : ∀ {x y : HtVert t}, (htGraph t).Adj x y → G.Adj (fFun x) (fFun y) := by
    intro x y hadj; rw [htGraph_adj] at hadj
    cases x <;> cases y <;> simp only [htAdj, fFun] at hadj ⊢
    · rcases hadj with h1 | h1
      · rw [← h1]; exact q.adj_getVert_succ (by omega)
      · rw [← h1]; exact (q.adj_getVert_succ (by omega)).symm
    · rw [hadj]; simpa using ha2
    · rw [hadj]; simpa using ha3
    · rw [hadj]; simpa [← hqlen] using hb2
    · rw [hadj]; simpa [← hqlen] using hb3
    · exact ha1.symm
    · rw [hadj]; simpa using ha2.symm
    · exact ha1
    · rw [hadj]; simpa using ha3.symm
    · exact hb1.symm
    · rw [hadj]; simpa [← hqlen] using hb2.symm
    · exact hb1
    · rw [hadj]; simpa [← hqlen] using hb3.symm
  let fCopy : Copy (htGraph t) G := ⟨⟨fFun, hhom⟩, hinj⟩
  exact ⟨embeddingOfIsAcyclicCopy hG (htGraph_connected t).preconnected fCopy,
    by change q.getVert 0 = a; simp, by change q.getVert t = b; simp [← hqlen]⟩

/-- A tree with two inner nodes at distance `t ≥ 1` has a $3$-induced copy of `htGraph t`. -/
theorem hasThreeInducedCopy_htGraph_of_isInnerNode {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {a b : V} (ha : IsInnerNode G a) (hb : IsInnerNode G b)
    {t : ℕ} (ht : 1 ≤ t) (hdist : G.dist a b = t) : HasThreeInducedCopy (htGraph t) G := by
  obtain ⟨q, hq, hqlen⟩ := hG.connected.exists_path_of_dist a b
  obtain ⟨f, _, _⟩ := exists_htGraph_embedding_of_isPath hG.isAcyclic ha hb ht q hq
    (hqlen.trans hdist)
  exact ⟨f.toCopy, isTInducedCopy_of_isAcyclic_of_preconnected hG.isAcyclic
    (htGraph_connected t).preconnected f.toCopy 3⟩

end GeneralizedDoubleStarAndInnerNodes

/-! ### 6. Unicyclic Cycle Structure, Root Projection, and Distance Decomposition -/

section UnicyclicStructure

/-- Vertices lying on at least one simple cycle of `G`. -/
def cycleVerts {V : Type*} (G : SimpleGraph V) : Set V :=
  {v : V | ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ v ∈ c.support}

/-- Edges lying on at least one simple cycle of `G`. -/
def cycleEdges {V : Type*} (G : SimpleGraph V) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ e ∈ c.edges}

/-- Deleting all cycle edges from any simple graph leaves an acyclic graph. -/
theorem deleteEdges_cycleEdges_isAcyclic {V : Type*} (G : SimpleGraph V) :
    (G.deleteEdges (cycleEdges G)).IsAcyclic := by
  intro u c hc
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil c.edges (by simp [hc.not_nil])
  have he_set := c.edges_subset_edgeSet he; rw [edgeSet_deleteEdges] at he_set
  exact he_set.2 ⟨u, c.map (Hom.ofLE (deleteEdges_le _)), hc.map Function.injective_id, by
    simpa [Sym2.map_id] using he⟩

private lemma fin_sub_val_eq_one_iff {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    (b - a).val = 1 ↔ b.1 = (a.1 + 1) % n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  have h1 : (b - a).val = 1 ↔ b - a = 1 := by simp [Fin.ext_iff]
  have h2 : b - a = 1 ↔ b = a + 1 := sub_eq_iff_eq_add.trans (by rw [add_comm 1 a])
  rw [h1, h2, Fin.ext_iff, Fin.val_add]; simp

/-- Every cycle walk `c` in `G` has `c.toSubgraph.coe` isomorphic to `cycleGraph c.length`. -/
noncomputable def isoCycleGraphOfIsCycle {V : Type*} {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hc : c.IsCycle) : cycleGraph c.length ≃g c.toSubgraph.coe :=
  { toEquiv := Equiv.ofBijective
      (fun i : Fin c.length ↦
        ⟨c.getVert i.1, c.mem_verts_toSubgraph.mpr (c.getVert_mem_support i.1)⟩)
      ⟨fun i j hij ↦ Fin.ext <| hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
          (by rw [Set.mem_ofPred_eq]; omega) (congrArg Subtype.val hij),
       fun ⟨w, hw⟩ ↦ by
        obtain ⟨k, hwk, _⟩ := Walk.mem_support_iff_exists_getVert.mp (c.mem_verts_toSubgraph.mp hw)
        by_cases hk : k < c.length
        · exact ⟨⟨k, hk⟩, Subtype.ext hwk⟩
        · exact ⟨⟨0, by have := hc.three_le_length; omega⟩,
            Subtype.ext (by simp [← hwk, show k = c.length by omega])⟩⟩
    map_rel_iff' := fun {i j} ↦ by
      change c.toSubgraph.Adj (c.getVert i.1) (c.getVert j.1) ↔ (cycleGraph c.length).Adj i j
      have hn3 := hc.three_le_length
      rw [c.toSubgraph_adj_iff, cycleGraph_adj', fin_sub_val_eq_one_iff hn3 j i,
        fin_sub_val_eq_one_iff hn3 i j]
      have hinj := fun {a : ℕ} {x : Fin c.length} (ha : a < c.length)
          (heq : c.getVert a = c.getVert x.1) ↦
        hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
          (by rw [Set.mem_ofPred_eq]; omega) heq
      refine ⟨?_, ?_⟩
      · rintro ⟨k, hsym, hklt⟩; let k1 := (k + 1) % c.length
        have hk1_vert : c.getVert (k + 1) = c.getVert k1 := by
          by_cases hk1 : k + 1 < c.length
          · simp [k1, Nat.mod_eq_of_lt hk1]
          · simp [k1, show k + 1 = c.length by omega]
        rw [hk1_vert, Sym2.eq_iff] at hsym
        have hk1_lt : k1 < c.length := Nat.mod_lt _ (by omega)
        rcases hsym with ⟨hki, hk1j⟩ | ⟨hkj, hk1i⟩
        · right; exact (hinj hk1_lt hk1j).symm.trans (by simp [k1, hinj hklt hki])
        · left; exact (hinj hk1_lt hk1i).symm.trans (by simp [k1, hinj hklt hkj])
      · have step : ∀ a b : Fin c.length, b.1 = (a.1 + 1) % c.length →
            ∃ k, s(c.getVert k, c.getVert (k + 1)) = s(c.getVert a.1, c.getVert b.1) ∧
              k < c.length := fun a b hba ↦ ⟨a.1, by
          by_cases hlt : a.1 + 1 < c.length; · rw [hba, Nat.mod_eq_of_lt hlt]
          · rw [show a.1 + 1 = c.length by omega] at hba ⊢; simp [hba], a.2⟩
        rintro (hij | hji)
        · obtain ⟨k, hk, hklt⟩ := step j i hij; exact ⟨k, hk.trans Sym2.eq_swap, hklt⟩
        · exact step i j hji }

@[simp]
theorem isoCycleGraphOfIsCycle_apply_coe {V : Type*} {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hc : c.IsCycle) (i : Fin c.length) :
    ((isoCycleGraphOfIsCycle c hc) i).1 = c.getVert i.1 := rfl

private lemma mem_cycleVerts_of_mem_cycleEdges {V : Type*} {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ cycleEdges G) {v : V} (hv : v ∈ e) : v ∈ cycleVerts G := by
  obtain ⟨u, c, hc, hec⟩ := he
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ⟨u, c, hc, c.fst_mem_support_of_mem_edges hec⟩
    · exact ⟨u, c, hc, c.snd_mem_support_of_mem_edges hec⟩

private lemma mem_tail_of_mem_support_ne_start {V : Type*} {G : SimpleGraph V}
    {a b t : V} {w : G.Walk a b} (ht : t ∈ w.support) (hta : t ≠ a) : t ∈ w.support.tail := by
  cases w with
  | nil => exact False.elim (hta (by simpa using ht))
  | cons _ _ => exact (List.mem_cons.mp ht).resolve_left hta

section FiniteUnicyclic

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In a unicyclic graph, any two unoriented simple cycles are equal. -/
theorem simpleCycle_eq_of_isUnicyclic (hG : G.IsUnicyclic) (γ₁ γ₂ : SimpleCycle G) : γ₁ = γ₂ := by
  obtain ⟨_, _, huniq⟩ := hG.existsUnique_simpleCycle
  exact (huniq γ₁ trivial).trans (huniq γ₂ trivial).symm

/-- In a unicyclic graph, `cycleEdges G` coincides with `c.edges` for every cycle walk `c`. -/
theorem mem_cycleEdges_iff_of_isCycle (hG : G.IsUnicyclic) {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {e : Sym2 V} : e ∈ cycleEdges G ↔ e ∈ c.edges := by
  refine ⟨fun ⟨_, c', hc', he'⟩ ↦ ?_, fun he ↦ ⟨u, c, hc, he⟩⟩
  have heq := simpleCycle_eq_of_isUnicyclic hG (.ofWalk c' hc') (.ofWalk c hc)
  simpa using (congrArg (fun γ : SimpleCycle G ↦ e ∈ γ.edges) heq).mp he'

/-- In a unicyclic graph, `cycleVerts G` coincides with `c.support` for every cycle walk `c`. -/
theorem mem_cycleVerts_iff_of_isCycle (hG : G.IsUnicyclic) {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {x : V} : x ∈ cycleVerts G ↔ x ∈ c.support := by
  classical
  refine ⟨fun ⟨v, c', hc', hx'⟩ ↦ ?_, fun hx ↦ ⟨u, c, hc, hx⟩⟩
  obtain ⟨hw, rfl | rfl⟩ := (SimpleCycle.ofWalk_eq_ofWalk_iff c hc c' hc').mp
    (simpleCycle_eq_of_isUnicyclic hG (.ofWalk c hc) (.ofWalk c' hc'))
  · exact (c.mem_support_rotate_iff v hw).mp hx'
  · rw [Walk.support_reverse, List.mem_reverse] at hx'; exact (c.mem_support_rotate_iff v hw).mp hx'

/-- Every cycle walk in a unicyclic graph defines an induced subgraph (chordless). -/
theorem isInduced_toSubgraph_of_isCycle (hG : G.IsUnicyclic) {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : c.toSubgraph.IsInduced := by
  classical
  intro x hx y hy hadj
  rw [Walk.mem_verts_toSubgraph] at hx hy; rw [Walk.adj_toSubgraph_iff_mem_edges]; by_contra hnot
  let c' := c.rotate x hx; have hy' : y ∈ c'.support := (c.mem_support_rotate_iff x hx).mpr hy
  let p := c'.takeUntil y hy'
  have hnot_rev : s(x, y) ∉ p.reverse.edges := by
    rw [Walk.edges_reverse, List.mem_reverse]
    exact fun he ↦ hnot ((c.rotate_edges x hx).mem_iff.mp (c'.edges_takeUntil_subset_edges hy' he))
  have hc₂ : (Walk.cons hadj p.reverse).IsCycle :=
    (Walk.cons_isCycle_iff p.reverse hadj).mpr ⟨((hc.rotate hx).isPath_takeUntil hy').reverse,
      hnot_rev⟩
  exact hnot ((mem_cycleEdges_iff_of_isCycle hG hc).mp ⟨x, _, hc₂, by simp⟩)

/-- Every vertex in a unicyclic graph reaches a unique cycle vertex in
`G.deleteEdges (cycleEdges G)`. -/
theorem existsUnique_cycleVerts_reachable_deleteEdges (hG : G.IsUnicyclic) (v : V) :
    ∃! x : V, x ∈ cycleVerts G ∧ (G.deleteEdges (cycleEdges G)).Reachable v x := by
  classical
  obtain ⟨u₀, c₀, hc₀⟩ := not_isAcyclic_iff_exists_isCycle.mp hG.not_isAcyclic
  have hex : ∀ {a b : V}, G.Walk a b → b ∈ cycleVerts G →
      ∃ x ∈ cycleVerts G, (G.deleteEdges (cycleEdges G)).Reachable a x := by
    intro a b w; induction w with
    | nil => exact fun ha ↦ ⟨_, ha, Reachable.refl _⟩
    | @cons a a' _ hadj _ ih =>
      intro hb; by_cases ha : a ∈ cycleVerts G; · exact ⟨a, ha, Reachable.refl a⟩
      · obtain ⟨x, hx, hrx⟩ := ih hb
        have hadj0 : (G.deleteEdges (cycleEdges G)).Adj a a' := by
          rw [deleteEdges_adj]
          exact ⟨hadj, fun he ↦ ha (mem_cycleVerts_of_mem_cycleEdges he (Sym2.mem_mk_left a a'))⟩
        exact ⟨x, hx, hadj0.reachable.trans hrx⟩
  obtain ⟨p₀⟩ := hG.1 v u₀; obtain ⟨x, hx, hrx⟩ := hex p₀ ⟨u₀, c₀, hc₀, c₀.start_mem_support⟩
  refine ⟨x, ⟨hx, hrx⟩, fun y ⟨hy, hry⟩ ↦ ?_⟩; by_contra hyx
  obtain ⟨q₀, hq₀, _⟩ := (hrx.symm.trans hry).exists_path_of_dist
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil q₀.edges
    (by simp [Walk.not_nil_of_ne (Ne.symm hyx)])
  have he₀_not : e₀ ∉ cycleEdges G :=
    (edgeSet_deleteEdges (cycleEdges G) ▸ q₀.edges_subset_edgeSet he₀).2
  let pG : G.Walk x y := q₀.map (Hom.ofLE (deleteEdges_le _))
  have hpG_not : ∀ e ∈ pG.edges, e ∉ cycleEdges G := fun e he ↦ by
    simp only [pG, Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq] at he
    exact (edgeSet_deleteEdges (cycleEdges G) ▸ q₀.edges_subset_edgeSet he).2
  have hx_supp : x ∈ c₀.support := (mem_cycleVerts_iff_of_isCycle hG hc₀).mp hx
  let cr := c₀.rotate x hx_supp; have hcr : cr.IsCycle := hc₀.rotate hx_supp
  have hy_cr : y ∈ cr.support :=
    (c₀.mem_support_rotate_iff x hx_supp).mpr ((mem_cycleVerts_iff_of_isCycle hG hc₀).mp hy)
  let qG : G.Walk x y := cr.takeUntil y hy_cr
  obtain ⟨ec, hec⟩ := List.exists_mem_of_ne_nil (cr.dropUntil y hy_cr).edges
    (by simp [Walk.not_nil_of_ne hyx])
  have hec_c₀ : ec ∈ c₀.edges := (c₀.rotate_edges x hx_supp).mem_iff.mp <| by
    rw [← (c₀.rotate x hx_supp).take_spec hy_cr, Walk.edges_append]
    exact List.mem_append_right _ hec
  have hTree : (G.deleteEdges {ec}).IsTree :=
    hG.deleteEdge_isTree_of_mem (γ := SimpleCycle.ofWalk c₀ hc₀) hec_c₀
  have hp_tr : ∀ e ∈ pG.edges, e ∈ (G.deleteEdges {ec}).edgeSet := fun e he ↦ by
    rw [edgeSet_deleteEdges]
    exact ⟨pG.edges_subset_edgeSet he, fun h ↦ hpG_not e he (h ▸ ⟨u₀, c₀, hc₀, hec_c₀⟩)⟩
  have hdisj := hcr.isTrail.disjoint_edges_takeUntil_dropUntil hy_cr
  have hq_tr : ∀ e ∈ qG.edges, e ∈ (G.deleteEdges {ec}).edgeSet := fun e he ↦ by
    rw [edgeSet_deleteEdges]
    exact ⟨qG.edges_subset_edgeSet he, fun h ↦ List.disjoint_left.mp hdisj he (h ▸ hec)⟩
  have heq_tr := Subtype.mk.inj ((hTree.isAcyclic.subsingleton_path x y).elim
    ⟨pG.transfer _ hp_tr, (hq₀.map Function.injective_id).transfer hp_tr⟩
    ⟨qG.transfer _ hq_tr, (hcr.isPath_takeUntil hy_cr).transfer hq_tr⟩)
  have hed := congrArg Walk.edges heq_tr; rw [Walk.edges_transfer, Walk.edges_transfer] at hed
  have he₀_pG : e₀ ∈ pG.edges := by simpa [pG, Sym2.map_id] using he₀
  rw [hed] at he₀_pG
  exact he₀_not ⟨u₀, c₀, hc₀,
    (c₀.rotate_edges x hx_supp).mem_iff.mp (cr.edges_takeUntil_subset_edges hy_cr he₀_pG)⟩

/-- Canonical cycle-root projection $\pi(v) \in C$ in a unicyclic graph `G`. -/
noncomputable def unicyclicProj (hG : G.IsUnicyclic) (v : V) : V :=
  (existsUnique_cycleVerts_reachable_deleteEdges hG v).choose

/-- `unicyclicProj hG v` lies on the unique cycle of `G`. -/
theorem unicyclicProj_mem_cycleVerts (hG : G.IsUnicyclic) (v : V) :
    unicyclicProj hG v ∈ cycleVerts G :=
  (existsUnique_cycleVerts_reachable_deleteEdges hG v).choose_spec.1.1

/-- `v` reaches `unicyclicProj hG v` in `G.deleteEdges (cycleEdges G)`. -/
theorem reachable_deleteEdges_unicyclicProj (hG : G.IsUnicyclic) (v : V) :
    (G.deleteEdges (cycleEdges G)).Reachable v (unicyclicProj hG v) :=
  (existsUnique_cycleVerts_reachable_deleteEdges hG v).choose_spec.1.2

/-- Uniqueness characterization of `unicyclicProj hG v`. -/
theorem eq_unicyclicProj_iff (hG : G.IsUnicyclic) {v x : V} :
    x = unicyclicProj hG v ↔ x ∈ cycleVerts G ∧ (G.deleteEdges (cycleEdges G)).Reachable v x :=
  ⟨fun h ↦ h ▸ ⟨unicyclicProj_mem_cycleVerts hG v, reachable_deleteEdges_unicyclicProj hG v⟩,
    (existsUnique_cycleVerts_reachable_deleteEdges hG v).choose_spec.2 x⟩

@[simp]
theorem unicyclicProj_eq_self_of_mem (hG : G.IsUnicyclic) {x : V} (hx : x ∈ cycleVerts G) :
    unicyclicProj hG x = x := ((eq_unicyclicProj_iff hG).mpr ⟨hx, Reachable.refl x⟩).symm

@[simp]
theorem unicyclicProj_idem (hG : G.IsUnicyclic) (v : V) :
    unicyclicProj hG (unicyclicProj hG v) = unicyclicProj hG v :=
  unicyclicProj_eq_self_of_mem hG (unicyclicProj_mem_cycleVerts hG v)

/-- Two vertices lie in the same forest component of `G.deleteEdges (cycleEdges G)` iff they share
`unicyclicProj`. -/
theorem reachable_deleteEdges_cycleEdges_iff (hG : G.IsUnicyclic) {u v : V} :
    (G.deleteEdges (cycleEdges G)).Reachable u v ↔ unicyclicProj hG u = unicyclicProj hG v :=
  ⟨fun huv ↦ ((eq_unicyclicProj_iff hG).mpr
    ⟨unicyclicProj_mem_cycleVerts hG v, huv.trans (reachable_deleteEdges_unicyclicProj hG v)⟩).symm,
    fun heq ↦ (reachable_deleteEdges_unicyclicProj hG u).trans
      (heq ▸ (reachable_deleteEdges_unicyclicProj hG v).symm)⟩

/-- Any edge between distinct `unicyclicProj` fibers is a cycle edge between cycle vertices. -/
theorem mem_cycleEdges_of_adj_of_unicyclicProj_ne (hG : G.IsUnicyclic) {u v : V}
    (hadj : G.Adj u v) (hne : unicyclicProj hG u ≠ unicyclicProj hG v) :
    s(u, v) ∈ cycleEdges G ∧ u ∈ cycleVerts G ∧ v ∈ cycleVerts G := by
  have he : s(u, v) ∈ cycleEdges G := by
    by_contra hnot
    exact hne ((reachable_deleteEdges_cycleEdges_iff hG).mp
      ((deleteEdges_adj.mpr ⟨hadj, hnot⟩).reachable))
  exact ⟨he, mem_cycleVerts_of_mem_cycleEdges he (Sym2.mem_mk_left u v),
    mem_cycleVerts_of_mem_cycleEdges he (Sym2.mem_mk_right u v)⟩

/-- Every walk between distinct `unicyclicProj` fibers passes through `unicyclicProj` of its start.
-/
theorem mem_support_of_unicyclicProj_ne (hG : G.IsUnicyclic) {u v : V} (p : G.Walk u v)
    (hne : unicyclicProj hG u ≠ unicyclicProj hG v) : unicyclicProj hG u ∈ p.support := by
  induction p with
  | nil => exact False.elim (hne rfl)
  | @cons a b _ hadj _ ih =>
    by_cases hab : unicyclicProj hG a = unicyclicProj hG b
    · rw [hab]; exact List.mem_cons_of_mem a (ih (hab ▸ hne))
    · rw [unicyclicProj_eq_self_of_mem hG
        (mem_cycleEdges_of_adj_of_unicyclicProj_ne hG hadj hab).2.1]
      exact Walk.start_mem_support _

private lemma unicyclicProj_eq_of_isPath_of_proj_eq (hG : G.IsUnicyclic) {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (huv : unicyclicProj hG u = unicyclicProj hG v)
    {w : V} (hw : w ∈ p.support) : unicyclicProj hG w = unicyclicProj hG u := by
  classical
  by_contra hne
  have hx₁ := mem_support_of_unicyclicProj_ne hG (p.takeUntil w hw) (Ne.symm hne)
  have hx₂ := mem_support_of_unicyclicProj_ne hG (p.dropUntil w hw).reverse
    (by rw [← huv]; exact Ne.symm hne)
  rw [Walk.support_reverse, List.mem_reverse, ← huv] at hx₂
  have hxw : unicyclicProj hG u ≠ w := fun h ↦ hne (h ▸ unicyclicProj_idem hG u)
  have hnd := hp.support_nodup; rw [← p.take_spec hw, Walk.support_append] at hnd
  exact (List.nodup_append.mp hnd).2.2 _ hx₁ _ (mem_tail_of_mem_support_ne_start hx₂ hxw) rfl

/-- Within a single `unicyclicProj` fiber, `G.dist` equals forest distance. -/
theorem unicyclic_dist_eq_of_proj_eq (hG : G.IsUnicyclic) {u v : V}
    (huv : unicyclicProj hG u = unicyclicProj hG v) :
    G.dist u v = (G.deleteEdges (cycleEdges G)).dist u v := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := ((reachable_deleteEdges_cycleEdges_iff hG).mpr huv).exists_walk_length_eq_dist
    rw [← hp, ← p.length_map (Hom.ofLE (deleteEdges_le _))]; exact G.dist_le _
  · obtain ⟨p, hp, hplen⟩ := hG.1.exists_path_of_dist u v
    have htr : ∀ e ∈ p.edges, e ∈ (G.deleteEdges (cycleEdges G)).edgeSet := fun e he ↦ by
      rw [edgeSet_deleteEdges]; refine ⟨p.edges_subset_edgeSet he, fun hec ↦ ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hpa := unicyclicProj_eq_of_isPath_of_proj_eq hG hp huv
          (p.fst_mem_support_of_mem_edges he)
        have hpb := unicyclicProj_eq_of_isPath_of_proj_eq hG hp huv
          (p.snd_mem_support_of_mem_edges he)
        rw [unicyclicProj_eq_self_of_mem hG
          (mem_cycleVerts_of_mem_cycleEdges hec (Sym2.mem_mk_left a b))] at hpa
        rw [unicyclicProj_eq_self_of_mem hG
          (mem_cycleVerts_of_mem_cycleEdges hec (Sym2.mem_mk_right a b))] at hpb
        exact (p.adj_of_mem_edges he).ne (hpa.trans hpb.symm)
    simpa [hplen] using (G.deleteEdges (cycleEdges G)).dist_le (p.transfer _ htr)

/-- Exact distance decomposition for distinct `unicyclicProj` fibers. -/
theorem unicyclic_dist_eq_of_proj_ne (hG : G.IsUnicyclic) {u v : V}
    (hne : unicyclicProj hG u ≠ unicyclicProj hG v) :
    G.dist u v = G.dist u (unicyclicProj hG u) + G.dist (unicyclicProj hG u) (unicyclicProj hG v) +
      G.dist v (unicyclicProj hG v) := by
  classical
  refine le_antisymm ?_ ?_
  · calc G.dist u v ≤ G.dist u (unicyclicProj hG u) + G.dist (unicyclicProj hG u) v :=
          hG.1.dist_triangle
      _ ≤ G.dist u (unicyclicProj hG u) +
            (G.dist (unicyclicProj hG u) (unicyclicProj hG v) + G.dist (unicyclicProj hG v) v) :=
          Nat.add_le_add_left hG.1.dist_triangle _
      _ = _ := by rw [SimpleGraph.dist_comm (G := G) (u := unicyclicProj hG v) (v := v), add_assoc]
  · obtain ⟨p, hp⟩ := hG.1.exists_walk_length_eq_dist u v
    have hpu : unicyclicProj hG u ∈ p.support := mem_support_of_unicyclicProj_ne hG p hne
    let p₁ := p.takeUntil (unicyclicProj hG u) hpu; let q := p.dropUntil (unicyclicProj hG u) hpu
    have hpv : unicyclicProj hG v ∈ q.support := by
      have hm := mem_support_of_unicyclicProj_ne hG q.reverse
        (by rw [unicyclicProj_idem]; exact hne.symm)
      rwa [Walk.support_reverse, List.mem_reverse] at hm
    let q₁ := q.takeUntil (unicyclicProj hG v) hpv; let q₂ := q.dropUntil (unicyclicProj hG v) hpv
    have h1 : p₁.length + q.length = p.length := by
      rw [← Walk.length_append]; exact congrArg Walk.length (p.take_spec hpu)
    have h2 : q₁.length + q₂.length = q.length := by
      rw [← Walk.length_append]; exact congrArg Walk.length (q.take_spec hpv)
    have d1 := G.dist_le p₁; have d2 := G.dist_le q₁
    have d3 := G.dist_le q₂.reverse; rw [Walk.length_reverse] at d3; omega

/-- Unified distance decomposition in any unicyclic graph `G`. -/
theorem unicyclic_dist_eq [DecidableEq V] (hG : G.IsUnicyclic) (u v : V) :
    G.dist u v = if unicyclicProj hG u = unicyclicProj hG v
      then (G.deleteEdges (cycleEdges G)).dist u v
      else G.dist u (unicyclicProj hG u) + G.dist (unicyclicProj hG u) (unicyclicProj hG v) +
        G.dist v (unicyclicProj hG v) := by
  split_ifs with h; · exact unicyclic_dist_eq_of_proj_eq hG h
  · exact unicyclic_dist_eq_of_proj_ne hG h

/-- In a unicyclic graph `G`, the unique cycle `c.toSubgraph` is isometric in `G`. -/
theorem edist_coe_toSubgraph_of_isCycle (hG : G.IsUnicyclic) {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (x y : c.toSubgraph.verts) : c.toSubgraph.coe.edist x y = G.edist x.1 y.1 := by
  classical
  refine le_antisymm ?_ (c.toSubgraph.hom.edist_le x y)
  obtain ⟨p, hp, hplen⟩ := hG.1.exists_path_of_dist x.1 y.1
  have hxC := (mem_cycleVerts_iff_of_isCycle hG hc).mpr (c.mem_verts_toSubgraph.mp x.2)
  have hyC := (mem_cycleVerts_iff_of_isCycle hG hc).mpr (c.mem_verts_toSubgraph.mp y.2)
  have hsupp : ∀ w ∈ p.support, w ∈ c.support := fun w hw ↦ by
    rw [← mem_cycleVerts_iff_of_isCycle hG hc]; by_contra hwC
    let z := unicyclicProj hG w
    have hzw : z ≠ w := fun h ↦ hwC (h ▸ unicyclicProj_mem_cycleVerts hG w)
    let p₁ := p.takeUntil w hw; let p₂ := p.dropUntil w hw
    have hnd := hp.support_nodup; rw [← p.take_spec hw, Walk.support_append] at hnd
    have hz_in1 : z ∈ p₁.support := by
      by_cases hzx : z = x.1; · exact hzx.symm ▸ p₁.start_mem_support
      · have hm := mem_support_of_unicyclicProj_ne hG p₁.reverse
          (by rw [unicyclicProj_eq_self_of_mem hG hxC]; exact fun h : z = x.1 ↦ hzx h)
        rwa [Walk.support_reverse, List.mem_reverse] at hm
    have hz_in2 : z ∈ p₂.support := by
      by_cases hzy : z = y.1; · exact hzy.symm ▸ p₂.end_mem_support
      · exact mem_support_of_unicyclicProj_ne hG p₂
          (by rw [unicyclicProj_eq_self_of_mem hG hyC]; exact hzy)
    exact (List.nodup_append.mp hnd).2.2 _ hz_in1 _ (mem_tail_of_mem_support_ne_start hz_in2 hzw)
      rfl
  have hInd := isInduced_toSubgraph_of_isCycle hG hc
  have hlift : ∀ {a b : V} (w : G.Walk a b) (ha : a ∈ c.toSubgraph.verts)
      (hb : b ∈ c.toSubgraph.verts), (∀ v ∈ w.support, v ∈ c.support) →
      ∃ w' : c.toSubgraph.coe.Walk ⟨a, ha⟩ ⟨b, hb⟩, w'.length = w.length := by
    intro a b w; induction w with
    | nil => exact fun _ _ _ ↦ ⟨Walk.nil, rfl⟩
    | @cons a a' _ hadj r ih =>
      intro ha hb hsub
      have ha' : a' ∈ c.toSubgraph.verts :=
        c.mem_verts_toSubgraph.mpr (hsub a' (List.mem_cons_of_mem a r.start_mem_support))
      obtain ⟨r', hr'⟩ := ih ha' hb (fun v hv ↦ hsub v (List.mem_cons_of_mem a hv))
      have hadj_c : c.toSubgraph.coe.Adj ⟨a, ha⟩ ⟨a', ha'⟩ := hInd ha ha' hadj
      exact ⟨Walk.cons hadj_c r', by rw [Walk.length_cons, hr', Walk.length_cons]⟩
  obtain ⟨p', hp'⟩ := hlift p x.2 y.2 hsupp
  calc c.toSubgraph.coe.edist x y ≤ p'.length := c.toSubgraph.coe.edist_le p'
    _ = G.dist x.1 y.1 := by rw [hp', hplen]
    _ = G.edist x.1 y.1 := (hG.1 x.1 y.1).coe_dist_eq_edist

/-- In a unicyclic graph `G`, `c.toSubgraph` is `$t$-induced` for all `t`. -/
theorem isTInduced_toSubgraph_of_isCycle (hG : G.IsUnicyclic) {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (t : ℕ) : IsTInduced G c.toSubgraph t :=
  fun x y _ ↦ edist_coe_toSubgraph_of_isCycle hG hc x y

end FiniteUnicyclic

end UnicyclicStructure

end Papers.arxiv_2403_06132
