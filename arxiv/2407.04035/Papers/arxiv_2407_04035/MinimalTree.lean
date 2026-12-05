module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula M. S. Fialho, Emanuel Juliano, Aldo
   Procacci, "A remark on the Whitney Broken Circuit Theorem", arXiv:2407.04035 (v1),
   https://arxiv.org/abs/2407.04035v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04035.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-!
# The Minimal-Tree Partition Scheme and Equivalence with Broken-Circuit-Free Forests

This module formalizes under standard Lean axioms the minimal-tree partition scheme `\bm{\mu}`
on a finite simple graph `G` endowed with a linear order on `G.edgeSet`, proves that `\bm{\mu}` is
a valid partition scheme (establishing unconditional nonemptiness of `PartitionScheme G` for every
finite simple graph), and proves the exact equality
`\mathcal{F}^{\bm{\mu}}_{\mathbb{G}} = \mathcal{F}^*_{\mathbb{G}}` between minimal-tree
scheme-free forests and Whitney broken-circuit-free forests in Paula M. S. Fialho, Emanuel Juliano,
and Aldo Procacci, *"A remark on the Whitney Broken Circuit Theorem"* (`arXiv:2407.04035v1`,
Section 1, lines 395–419):

1. **Unique tree paths and minimal-tree upper graphs**: `treePath`, `minimalTreeGraph`,
   `minimalTreeChords`, `minimalTreeGraph_mem_connectedSpanningSubgraphs`, and
   `spannedEdges_minimalTreeGraph_eq_disjUnion`.
2. **Interval partition property and scheme construction**:
   `existsUnique_spanningTree_minimalTreeGraph`, `minimalTreeLocalScheme`, `minimalTreeScheme`, and
   `instNonemptyPartitionScheme`.
3. **Fixed-point characterization and broken-circuit-free forest equivalence**:
   `minimalTreeGraph_eq_self_iff`,
   `schemeFreeForests_minimalTreeScheme_eq_brokenCircuitFreeForests`, and
   `sum_schemeFreeForests_minimalTreeScheme_eq`.

## Main declarations

- `Papers.arxiv_2407_04035.treePath`
- `Papers.arxiv_2407_04035.minimalTreeGraph`
- `Papers.arxiv_2407_04035.minimalTreeChords`
- `Papers.arxiv_2407_04035.existsUnique_spanningTree_minimalTreeGraph`
- `Papers.arxiv_2407_04035.minimalTreeLocalScheme`
- `Papers.arxiv_2407_04035.minimalTreeScheme`
- `Papers.arxiv_2407_04035.instNonemptyPartitionScheme`
- `Papers.arxiv_2407_04035.minimalTreeGraph_eq_self_iff`
- `Papers.arxiv_2407_04035.schemeFreeForests_minimalTreeScheme_eq_brokenCircuitFreeForests`

## Source correspondence

- `main.tex` (`arXiv:2407.04035v1`, Section 1, lines 395–419):
  - Lines 402–406: `treePath`, `minimalTreeGraph`, `minimalTreeChords`,
    `tree_le_minimalTreeGraph`, `minimalTreeGraph_le_inducedGraph`,
    `minimalTreeGraph_mem_connectedSpanningSubgraphs`, `spannedEdges_minimalTreeGraph_eq_disjUnion`,
    `spannedEdges_minimalTreeGraph_eq_union`
  - Lines 407–412: `existsUnique_spanningTree_minimalTreeGraph`, `minimalTreeLocalScheme`,
    `minimalTreeScheme`, `instNonemptyPartitionScheme`
  - Lines 413–419: `minimalTreeGraph_eq_self_iff`, `minimalTreeChords_eq_empty_iff`,
    `schemeFreeForests_minimalTreeScheme_eq_brokenCircuitFreeForests`,
    `sum_schemeFreeForests_minimalTreeScheme_eq`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_04035

/-! ### 1. Unique tree paths and the minimal-tree graph `\mu_R(\tau)` -/

/-- Unique simple path `p^\tau_{xy}` in a spanning tree `τ : spanningTrees G R` from `x` to `y`. -/
noncomputable def treePath {V : Type*} {G : SimpleGraph V} {R : Finset V}
    (τ : spanningTrees G R) (x y : R) : τ.1.Walk x y :=
  ((mem_spanningTrees.mp τ.2).2.existsUnique_path x y).choose

/-- Definitional unfolding of `treePath`. -/
theorem treePath_def {V : Type*} {G : SimpleGraph V} {R : Finset V}
    (τ : spanningTrees G R) (x y : R) :
    treePath τ x y = ((mem_spanningTrees.mp τ.2).2.existsUnique_path x y).choose := by rfl

/-- The walk `treePath τ x y` is a simple path in `τ.1`. -/
@[simp] theorem treePath_isPath {V : Type*} {G : SimpleGraph V} {R : Finset V}
    (τ : spanningTrees G R) (x y : R) : (treePath τ x y).IsPath :=
  ((mem_spanningTrees.mp τ.2).2.existsUnique_path x y).choose_spec.1

/-- Any simple path in `τ.1` from `x` to `y` coincides with `treePath τ x y`. -/
theorem eq_treePath_of_isPath {V : Type*} {G : SimpleGraph V} {R : Finset V}
    {τ : spanningTrees G R} {x y : R} {p : τ.1.Walk x y} (hp : p.IsPath) :
    p = treePath τ x y :=
  ((mem_spanningTrees.mp τ.2).2.existsUnique_path x y).choose_spec.2 p hp

/-- The unique tree path from `x` to itself is the empty walk `.nil`. -/
@[simp] theorem treePath_self {V : Type*} {G : SimpleGraph V} {R : Finset V}
    (τ : spanningTrees G R) (x : R) : treePath τ x x = .nil :=
  (eq_treePath_of_isPath SimpleGraph.Walk.IsPath.nil).symm

/-- Reversing `treePath τ x y` yields `treePath τ y x`. -/
@[simp] theorem treePath_reverse {V : Type*} {G : SimpleGraph V} {R : Finset V}
    (τ : spanningTrees G R) (x y : R) : (treePath τ x y).reverse = treePath τ y x :=
  eq_treePath_of_isPath (treePath_isPath τ x y).reverse

/-- Between adjacent vertices in `τ.1`, `treePath τ x y` is the single-edge walk. -/
theorem treePath_eq_cons_nil_of_adj {V : Type*} {G : SimpleGraph V} {R : Finset V}
    {τ : spanningTrees G R} {x y : R} (h : τ.1.Adj x y) :
    treePath τ x y = .cons h .nil :=
  (eq_treePath_of_isPath (SimpleGraph.Path.singleton h).2).symm

private lemma mem_lifted_treePath_edges_symm {V : Type*} {G : SimpleGraph V} {R : Finset V}
    (τ : spanningTrees G R) (x y : R) {e : Sym2 V} :
    e ∈ (treePath τ x y).edges.map (Sym2.map Subtype.val) ↔
      e ∈ (treePath τ y x).edges.map (Sym2.map Subtype.val) := by
  rw [← treePath_reverse τ x y, SimpleGraph.Walk.edges_reverse, List.map_reverse, List.mem_reverse]

/-- Connected spanning subgraph `\mu_R(\tau)` associated to `τ : spanningTrees G R` under the
minimal-tree partition scheme: its edges are the edges of `τ.1` together with all chords `{x, y}`
in `inducedGraph G R` strictly larger than every edge of `treePath τ x y` under `ord`. -/
def minimalTreeGraph {V : Type*} (G : SimpleGraph V) [ord : LinearOrder G.edgeSet]
    {R : Finset V} (τ : spanningTrees G R) : SimpleGraph R where
  Adj x y :=
    τ.1.Adj x y ∨
      ∃ hxy : G.Adj x.1 y.1, ¬ τ.1.Adj x y ∧
        ∀ e' : G.edgeSet,
          (e' : Sym2 V) ∈ (treePath τ x y).edges.map (Sym2.map Subtype.val) →
            @LT.lt G.edgeSet ord.toLT e' ⟨s(x.1, y.1), G.mem_edgeSet.mpr hxy⟩
  symm := ⟨fun x y h ↦ by
    rcases h with hadj | ⟨hxy, hnadj, hmax⟩
    · exact .inl hadj.symm
    · refine .inr ⟨hxy.symm, mt τ.1.adj_symm hnadj, fun e' he' ↦ ?_⟩
      have he_eq : (⟨s(y.1, x.1), G.mem_edgeSet.mpr hxy.symm⟩ : G.edgeSet) =
          ⟨s(x.1, y.1), G.mem_edgeSet.mpr hxy⟩ := Subtype.ext Sym2.eq_swap
      rw [he_eq]
      exact hmax e' ((mem_lifted_treePath_edges_symm τ x y).mpr he')⟩
  loopless := ⟨fun x h ↦ by
    rcases h with hadj | ⟨hxx, _, _⟩
    · exact τ.1.loopless.irrefl x hadj
    · exact G.loopless.irrefl x.1 hxx⟩

/-- Definitional unfolding of adjacency in `minimalTreeGraph`. -/
@[simp, grind =] theorem minimalTreeGraph_adj {V : Type*} (G : SimpleGraph V)
    [ord : LinearOrder G.edgeSet] {R : Finset V} {τ : spanningTrees G R} {x y : R} :
    (minimalTreeGraph G τ).Adj x y ↔
      τ.1.Adj x y ∨
        ∃ hxy : G.Adj x.1 y.1, ¬ τ.1.Adj x y ∧
          ∀ e' : G.edgeSet,
            (e' : Sym2 V) ∈ (treePath τ x y).edges.map (Sym2.map Subtype.val) →
              @LT.lt G.edgeSet ord.toLT e' ⟨s(x.1, y.1), G.mem_edgeSet.mpr hxy⟩ := Iff.rfl

/-- Every spanning tree `τ` is a spanning subgraph of `minimalTreeGraph G τ`. -/
theorem tree_le_minimalTreeGraph {V : Type*} (G : SimpleGraph V) [LinearOrder G.edgeSet]
    {R : Finset V} (τ : spanningTrees G R) :
    τ.1 ≤ minimalTreeGraph G τ :=
  fun _ _ hadj ↦ .inl hadj

/-- `minimalTreeGraph G τ` is a spanning subgraph of `inducedGraph G R`. -/
theorem minimalTreeGraph_le_inducedGraph {V : Type*} (G : SimpleGraph V) [LinearOrder G.edgeSet]
    {R : Finset V} (τ : spanningTrees G R) :
    minimalTreeGraph G τ ≤ inducedGraph G R := by
  intro x y h
  rcases h with hadj | ⟨hxy, _, _⟩
  · exact (mem_spanningTrees.mp τ.2).1 hadj
  · exact inducedGraph_adj.mpr hxy

/-- `minimalTreeGraph G τ` is connected. -/
theorem minimalTreeGraph_connected {V : Type*} (G : SimpleGraph V) [LinearOrder G.edgeSet]
    {R : Finset V} (τ : spanningTrees G R) :
    (minimalTreeGraph G τ).Connected :=
  (mem_spanningTrees.mp τ.2).2.connected.mono (tree_le_minimalTreeGraph G τ)

/-- `minimalTreeGraph G τ` belongs to `connectedSpanningSubgraphs G R`. -/
theorem minimalTreeGraph_mem_connectedSpanningSubgraphs {V : Type*} (G : SimpleGraph V)
    [LinearOrder G.edgeSet] {R : Finset V} (τ : spanningTrees G R) :
    minimalTreeGraph G τ ∈ connectedSpanningSubgraphs G R :=
  mem_connectedSpanningSubgraphs.mpr
    ⟨minimalTreeGraph_le_inducedGraph G τ, minimalTreeGraph_connected G τ⟩

private lemma coe_mk_mem_spannedEdges {V : Type*} {R : Finset V} {g : SimpleGraph R}
    {x y : R} : s(x.1, y.1) ∈ spannedEdges g ↔ g.Adj x y := by
  rw [mk_mem_spannedEdges]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨x.2, y.2, h⟩⟩

/-- Finite set `E_\tau^*` of chords of `inducedGraph G R` added to `τ` in `minimalTreeGraph G τ`. -/
noncomputable def minimalTreeChords {V : Type*} (G : SimpleGraph V) [LinearOrder G.edgeSet]
    {R : Finset V} (τ : spanningTrees G R) : Finset (Sym2 V) :=
  spannedEdges (minimalTreeGraph G τ \ τ.1)

/-- Definitional unfolding of `minimalTreeChords`. -/
theorem minimalTreeChords_def {V : Type*} (G : SimpleGraph V) [LinearOrder G.edgeSet]
    {R : Finset V} (τ : spanningTrees G R) :
    minimalTreeChords G τ = spannedEdges (minimalTreeGraph G τ \ τ.1) := by rfl

/-- Vertex-pair characterization of `minimalTreeChords G τ`: `{u, v}` belongs to `E_\tau^*` iff
`u, v ∈ R`, `{u, v}` is an edge of `G` not in `τ`, and `{u, v}` exceeds every edge of
`treePath τ ⟨u, hu⟩ ⟨v, hv⟩` under `ord`. -/
theorem mk_mem_minimalTreeChords {V : Type*} (G : SimpleGraph V) [ord : LinearOrder G.edgeSet]
    {R : Finset V} {τ : spanningTrees G R} {u v : V} :
    s(u, v) ∈ minimalTreeChords G τ ↔
      ∃ (hu : u ∈ R) (hv : v ∈ R) (huv : G.Adj u v),
        ¬ τ.1.Adj ⟨u, hu⟩ ⟨v, hv⟩ ∧
          ∀ e' : G.edgeSet,
            (e' : Sym2 V) ∈ (treePath τ ⟨u, hu⟩ ⟨v, hv⟩).edges.map (Sym2.map Subtype.val) →
              @LT.lt G.edgeSet ord.toLT e' ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ := by
  rw [minimalTreeChords_def, mk_mem_spannedEdges]
  refine exists_congr fun hu ↦ exists_congr fun hv ↦ ?_
  rw [SimpleGraph.sdiff_adj, minimalTreeGraph_adj G]
  constructor
  · rintro ⟨hadj | ⟨huv, hnadj, hmax⟩, hnadj'⟩
    · exact False.elim (hnadj' hadj)
    · exact ⟨huv, hnadj, hmax⟩
  · rintro ⟨huv, hnadj, hmax⟩
    exact ⟨.inr ⟨huv, hnadj, hmax⟩, hnadj⟩

/-- The tree edges `spannedEdges τ.1` and the chord set `minimalTreeChords G τ` are disjoint. -/
theorem disjoint_spannedEdges_minimalTreeChords {V : Type*} (G : SimpleGraph V)
    [LinearOrder G.edgeSet] {R : Finset V} (τ : spanningTrees G R) :
    Disjoint (spannedEdges τ.1) (minimalTreeChords G τ) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  obtain ⟨e', he', rfl⟩ := mem_spannedEdges.mp he₁
  induction e' with | h x y =>
    rw [minimalTreeChords_def, Sym2.map_mk, coe_mk_mem_spannedEdges, SimpleGraph.sdiff_adj] at he₂
    exact he₂.2 (τ.1.mem_edgeSet.mp he')

/-- Membership in `spannedEdges (minimalTreeGraph G τ)` decomposes into `spannedEdges τ.1` and
`minimalTreeChords G τ`. -/
theorem mem_spannedEdges_minimalTreeGraph {V : Type*} (G : SimpleGraph V) [LinearOrder G.edgeSet]
    {R : Finset V} {τ : spanningTrees G R} {e : Sym2 V} :
    e ∈ spannedEdges (minimalTreeGraph G τ) ↔
      e ∈ spannedEdges τ.1 ∨ e ∈ minimalTreeChords G τ := by
  induction e with | h u v =>
    rw [minimalTreeChords_def, mk_mem_spannedEdges, mk_mem_spannedEdges, mk_mem_spannedEdges]
    refine ⟨fun ⟨hu, hv, hm⟩ ↦ ?_, ?_⟩
    · by_cases hτ : τ.1.Adj ⟨u, hu⟩ ⟨v, hv⟩
      · exact .inl ⟨hu, hv, hτ⟩
      · refine .inr ⟨hu, hv, ?_⟩
        rw [SimpleGraph.sdiff_adj]
        exact ⟨hm, hτ⟩
    · rintro (⟨hu, hv, hτ⟩ | ⟨hu, hv, hsdiff⟩)
      · exact ⟨hu, hv, tree_le_minimalTreeGraph G τ hτ⟩
      · rw [SimpleGraph.sdiff_adj] at hsdiff
        exact ⟨hu, hv, hsdiff.1⟩

/-- Disjoint-union decomposition `E_{\mu_R(\tau)} = E_\tau \sqcup E_\tau^*` without decidable
equality on vertices. -/
theorem spannedEdges_minimalTreeGraph_eq_disjUnion {V : Type*} (G : SimpleGraph V)
    [LinearOrder G.edgeSet] {R : Finset V} (τ : spanningTrees G R) :
    spannedEdges (minimalTreeGraph G τ) =
      (spannedEdges τ.1).disjUnion (minimalTreeChords G τ)
        (disjoint_spannedEdges_minimalTreeChords G τ) := by
  ext e
  rw [Finset.mem_disjUnion, mem_spannedEdges_minimalTreeGraph]

/-- Finset union decomposition `E_{\mu_R(\tau)} = E_\tau \cup E_\tau^*`. -/
theorem spannedEdges_minimalTreeGraph_eq_union {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [LinearOrder G.edgeSet] {R : Finset V} (τ : spanningTrees G R) :
    spannedEdges (minimalTreeGraph G τ) = spannedEdges τ.1 ∪ minimalTreeChords G τ := by
  ext e
  rw [Finset.mem_union, mem_spannedEdges_minimalTreeGraph]

/-! ### 2. Validity of the minimal-tree partition scheme (`\mu_R` and `\bm{\mu}`) -/

private lemma mem_edgeSet_of_mem_spannedEdges_le {V : Type*} {G : SimpleGraph V} {R : Finset V}
    {g : SimpleGraph R} (hg : g ≤ inducedGraph G R) {e : Sym2 V} (he : e ∈ spannedEdges g) :
    e ∈ G.edgeSet := by
  obtain ⟨e', he', rfl⟩ := mem_spannedEdges.mp he
  induction e' with | h x y =>
    exact G.mem_edgeSet.mpr (inducedGraph_adj.mp (hg (g.mem_edgeSet.mp he')))

private noncomputable def localEdgesIn {V : Type*} (G : SimpleGraph V) {R : Finset V}
    (g : SimpleGraph R) (hg : g ≤ inducedGraph G R) : Finset G.edgeSet :=
  (spannedEdges g).attach.map
    ⟨fun (e : {x // x ∈ spannedEdges g}) ↦
        (⟨e.1, mem_edgeSet_of_mem_spannedEdges_le hg e.2⟩ : G.edgeSet),
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 V) h)⟩

@[simp] private lemma mem_localEdgesIn {V : Type*} {G : SimpleGraph V} {R : Finset V}
    {g : SimpleGraph R} (hg : g ≤ inducedGraph G R) {e : G.edgeSet} :
    e ∈ localEdgesIn G g hg ↔ (e : Sym2 V) ∈ spannedEdges g := by
  simp only [localEdgesIn, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨_, hx, heq⟩ ↦ heq ▸ hx, fun he ↦ ⟨e.1, he, Subtype.ext rfl⟩⟩

private lemma card_localEdgesIn {V : Type*} {G : SimpleGraph V} {R : Finset V}
    {g : SimpleGraph R} (hg : g ≤ inducedGraph G R) :
    (localEdgesIn G g hg).card = Nat.card g.edgeSet := by
  rw [localEdgesIn, Finset.card_map, Finset.card_attach, card_spannedEdges, card_graphEdges]

private lemma localEdgesIn_inj {V : Type*} {G : SimpleGraph V} {R : Finset V}
    {g₁ g₂ : SimpleGraph R} (hg₁ : g₁ ≤ inducedGraph G R) (hg₂ : g₂ ≤ inducedGraph G R) :
    localEdgesIn G g₁ hg₁ = localEdgesIn G g₂ hg₂ ↔ g₁ = g₂ := by
  refine ⟨fun h ↦ spannedEdges_inj.mp ?_, fun h ↦ by subst h; rfl⟩
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hm : (⟨x, mem_edgeSet_of_mem_spannedEdges_le hg₁ hx⟩ : G.edgeSet) ∈
        localEdgesIn G g₁ hg₁ := (mem_localEdgesIn hg₁).mpr hx
    rw [h, mem_localEdgesIn] at hm
    exact hm
  · have hm : (⟨x, mem_edgeSet_of_mem_spannedEdges_le hg₂ hx⟩ : G.edgeSet) ∈
        localEdgesIn G g₂ hg₂ := (mem_localEdgesIn hg₂).mpr hx
    rw [← h, mem_localEdgesIn] at hm
    exact hm

private lemma not_mem_sdiff_minimalTreeGraph {V : Type*} {G : SimpleGraph V}
    [ord : LinearOrder G.edgeSet] {R : Finset V} {g : SimpleGraph R}
    {τ₁ τ₂ : spanningTrees G R} (hτ₁_g : τ₁.1 ≤ g) (hg_μ₂ : g ≤ minimalTreeGraph G τ₂)
    {e_min : G.edgeSet}
    (he₁ : (e_min : Sym2 V) ∈ spannedEdges τ₁.1)
    (he₂ : (e_min : Sym2 V) ∉ spannedEdges τ₂.1)
    (hmin : ∀ f : G.edgeSet,
      ((f : Sym2 V) ∈ spannedEdges τ₁.1 ∧ (f : Sym2 V) ∉ spannedEdges τ₂.1 ∨
       (f : Sym2 V) ∈ spannedEdges τ₂.1 ∧ (f : Sym2 V) ∉ spannedEdges τ₁.1) →
        @LE.le G.edgeSet ord.toLE e_min f) :
    False := by
  obtain ⟨e_R, he_R, he_eq⟩ := mem_spannedEdges.mp he₁
  induction e_R with | h x y =>
    have hxy₁ : τ₁.1.Adj x y := τ₁.1.mem_edgeSet.mp he_R
    have hnadj₂ : ¬ τ₂.1.Adj x y := fun h ↦ he₂ (he_eq ▸ coe_mk_mem_spannedEdges.mpr h)
    have hadj_μ₂ : (minimalTreeGraph G τ₂).Adj x y := hg_μ₂ (hτ₁_g hxy₁)
    rcases (minimalTreeGraph_adj G).mp hadj_μ₂ with hxy₂ | ⟨hxyG, -, hmax⟩
    · exact hnadj₂ hxy₂
    · have he_sub : (⟨s(x.1, y.1), G.mem_edgeSet.mpr hxyG⟩ : G.edgeSet) = e_min :=
        Subtype.ext he_eq
      have hp_in_τ₁ : ∀ d ∈ (treePath τ₂ x y).edges, d ∈ τ₁.1.edgeSet := by
        intro d hd
        induction d with | h u v =>
          have huv₂ : τ₂.1.Adj u v := (treePath τ₂ x y).adj_of_mem_edges hd
          have huvG : G.Adj u.1 v.1 := inducedGraph_adj.mp ((mem_spanningTrees.mp τ₂.2).1 huv₂)
          let f : G.edgeSet := ⟨s(u.1, v.1), G.mem_edgeSet.mpr huvG⟩
          have hf_mem : (f : Sym2 V) ∈ (treePath τ₂ x y).edges.map (Sym2.map Subtype.val) :=
            List.mem_map.mpr ⟨s(u, v), hd, rfl⟩
          have hf_lt : @LT.lt G.edgeSet ord.toLT f e_min := he_sub ▸ hmax f hf_mem
          rw [SimpleGraph.mem_edgeSet]
          by_contra hnadj₁
          have hf_le : @LE.le G.edgeSet ord.toLE e_min f :=
            hmin f (.inr ⟨coe_mk_mem_spannedEdges.mpr huv₂,
              mt coe_mk_mem_spannedEdges.mp hnadj₁⟩)
          exact (@not_le G.edgeSet ord _ _).mpr hf_lt hf_le
      let q : τ₁.1.Walk x y := (treePath τ₂ x y).transfer τ₁.1 hp_in_τ₁
      have hq_path : q.IsPath := (treePath_isPath τ₂ x y).transfer hp_in_τ₁
      have hq_eq : q = .cons hxy₁ .nil :=
        (eq_treePath_of_isPath hq_path).trans (treePath_eq_cons_nil_of_adj hxy₁)
      have hmem_edges : s(x, y) ∈ (treePath τ₂ x y).edges := by
        have htr : q.edges = (treePath τ₂ x y).edges := SimpleGraph.Walk.edges_transfer _ _
        rw [← htr, hq_eq]
        simp
      exact hnadj₂ ((treePath τ₂ x y).adj_of_mem_edges hmem_edges)

private lemma localEdgesIn_exchange {V : Type*} {G : SimpleGraph V} {R : Finset V}
    [DecidableEq G.edgeSet] {τ : SimpleGraph R} (hτ : τ ≤ inducedGraph G R) {x y u v : R}
    (hxyG : G.Adj x.1 y.1) (huv : τ.Adj u v) (hne : s(x, y) ≠ s(u, v))
    (h'_le : (τ ⊔ SimpleGraph.edge x y).deleteEdges {s(u, v)} ≤ inducedGraph G R) :
    localEdgesIn G ((τ ⊔ SimpleGraph.edge x y).deleteEdges {s(u, v)}) h'_le =
      insert ⟨s(x.1, y.1), G.mem_edgeSet.mpr hxyG⟩
        ((localEdgesIn G τ hτ).erase
          ⟨s(u.1, v.1), G.mem_edgeSet.mpr (inducedGraph_adj.mp (hτ huv))⟩) := by
  ext e
  simp only [mem_localEdgesIn, Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro he
    obtain ⟨d, hd, hmap⟩ := mem_spannedEdges.mp he
    induction d with | h a b =>
      have hab' : ((τ ⊔ SimpleGraph.edge x y).deleteEdges {s(u, v)}).Adj a b :=
        SimpleGraph.mem_edgeSet _ |>.mp hd
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, Set.mem_singleton_iff] at hab'
      rcases hab' with ⟨hab_τ | hab_edge, hab_ne⟩
      · right
        refine ⟨fun hef ↦ hab_ne ?_, hmap ▸ coe_mk_mem_spannedEdges.mpr hab_τ⟩
        have hval : Sym2.map Subtype.val s(a, b) = Sym2.map Subtype.val s(u, v) :=
          hmap.trans (congrArg Subtype.val hef)
        exact Sym2.map.injective Subtype.val_injective hval
      · left
        have hs : s(x, y) = s(a, b) := ((SimpleGraph.adj_edge x y).mp hab_edge).1
        exact Subtype.ext (hmap.symm.trans (congrArg (Sym2.map Subtype.val) hs.symm))
  · rintro (rfl | ⟨hef, he_τ⟩)
    · refine coe_mk_mem_spannedEdges.mpr ?_
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, Set.mem_singleton_iff]
      exact ⟨.inr ((SimpleGraph.edge_adj x y x y).mpr
        ⟨.inl ⟨rfl, rfl⟩, Subtype.coe_ne_coe.mp hxyG.ne⟩), hne⟩
    · obtain ⟨d, hd, hmap⟩ := mem_spannedEdges.mp he_τ
      induction d with | h a b =>
        have hab_τ : τ.Adj a b := τ.mem_edgeSet.mp hd
        rw [← hmap, Sym2.map_mk, coe_mk_mem_spannedEdges, SimpleGraph.deleteEdges_adj,
          SimpleGraph.sup_adj, Set.mem_singleton_iff]
        refine ⟨.inl hab_τ, fun hs ↦ hef ?_⟩
        exact Subtype.ext (hmap.symm.trans (congrArg (Sym2.map Subtype.val) hs))

/-- **Interval partition theorem for the minimal-tree map**: every connected spanning subgraph
`g ∈ connectedSpanningSubgraphs G R` belongs to `[τ, minimalTreeGraph G τ]` for a unique spanning
tree `τ : spanningTrees G R`. -/
theorem existsUnique_spanningTree_minimalTreeGraph {V : Type*} (G : SimpleGraph V)
    [ord : LinearOrder G.edgeSet] (R : Finset V) {g : SimpleGraph R}
    (hg : g ∈ connectedSpanningSubgraphs G R) :
    ∃! τ : spanningTrees G R, τ.1 ≤ g ∧ g ≤ minimalTreeGraph G τ := by
  classical
  obtain ⟨hg_ind, hg_conn⟩ := mem_connectedSpanningSubgraphs.mp hg
  -- Existence: choose a spanning tree of `g` of minimum `ord`-rank sum.
  obtain ⟨τ₀, hτ₀_g, hτ₀_tree⟩ := hg_conn.exists_isTree_le
  let S : Finset (spanningTrees G R) := Finset.univ.filter fun τ : spanningTrees G R ↦ τ.1 ≤ g
  have hS_ne : S.Nonempty :=
    ⟨⟨τ₀, mem_spanningTrees.mpr ⟨hτ₀_g.trans hg_ind, hτ₀_tree⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ₀_g⟩⟩
  let A : Finset G.edgeSet := localEdgesIn G (inducedGraph G R) le_rfl
  let edgeRank : G.edgeSet → ℕ :=
    fun e ↦ (A.filter fun e' ↦ @LT.lt G.edgeSet ord.toLT e' e).card
  have hrank_strict : ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ∈ A →
      @LT.lt G.edgeSet ord.toLT e₁ e₂ → edgeRank e₁ < edgeRank e₂ := by
    intro e₁ e₂ he₁ hlt
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
    · intro e' he'
      obtain ⟨he'A, he'₁⟩ := Finset.mem_filter.mp he'
      exact Finset.mem_filter.mpr ⟨he'A, @lt_trans G.edgeSet ord.toPreorder e' e₁ e₂ he'₁ hlt⟩
    · exact ⟨e₁, Finset.mem_filter.mpr ⟨he₁, hlt⟩,
        fun h ↦ @lt_irrefl G.edgeSet ord.toPreorder e₁ (Finset.mem_filter.mp h).2⟩
  let treeWeight : spanningTrees G R → ℕ :=
    fun τ ↦ ∑ e ∈ localEdgesIn G τ.1 (mem_spanningTrees.mp τ.2).1, edgeRank e
  obtain ⟨τ, hτS, hτ_min⟩ := Finset.exists_min_image S treeWeight hS_ne
  have hτ_le_g : τ.1 ≤ g := (Finset.mem_filter.mp hτS).2
  have hτ_ind : τ.1 ≤ inducedGraph G R := (mem_spanningTrees.mp τ.2).1
  have hτ_tree : τ.1.IsTree := (mem_spanningTrees.mp τ.2).2
  have hg_le_μ : g ≤ minimalTreeGraph G τ := by
    intro x y hxy_g
    by_cases hxy_τ : τ.1.Adj x y
    · exact .inl hxy_τ
    · have hxyG : G.Adj x.1 y.1 := inducedGraph_adj.mp (hg_ind hxy_g)
      refine .inr ⟨hxyG, hxy_τ, fun f hf_path ↦ ?_⟩
      let e_xy : G.edgeSet := ⟨s(x.1, y.1), G.mem_edgeSet.mpr hxyG⟩
      obtain ⟨d, hd_mem, hd_eq⟩ := List.mem_map.mp hf_path
      induction d with | h u v =>
        have huv_τ : τ.1.Adj u v := (treePath τ x y).adj_of_mem_edges hd_mem
        have hf_eq : f = ⟨s(u.1, v.1), G.mem_edgeSet.mpr (inducedGraph_adj.mp (hτ_ind huv_τ))⟩ :=
          Subtype.ext hd_eq.symm
        have he_xy_notMem : e_xy ∉ localEdgesIn G τ.1 hτ_ind := by
          rw [mem_localEdgesIn, coe_mk_mem_spannedEdges]
          exact hxy_τ
        have hf_mem_τ : f ∈ localEdgesIn G τ.1 hτ_ind := by
          rw [mem_localEdgesIn, ← hd_eq, Sym2.map_mk, coe_mk_mem_spannedEdges]
          exact huv_τ
        have hne_sym : s(x, y) ≠ s(u, v) :=
          fun hs ↦ hxy_τ (τ.1.mem_edgeSet.mp (hs.symm ▸ τ.1.mem_edgeSet.mpr huv_τ))
        let τ_add : SimpleGraph R := τ.1 ⊔ SimpleGraph.edge x y
        let τ' : SimpleGraph R := τ_add.deleteEdges {s(u, v)}
        have hτ'_le_g : τ' ≤ g :=
          (SimpleGraph.deleteEdges_le _).trans
            (sup_le hτ_le_g ((SimpleGraph.edge_le_iff g).mpr (.inr hxy_g)))
        have hτ'_ind : τ' ≤ inducedGraph G R := hτ'_le_g.trans hg_ind
        -- Show `τ'` is connected by exhibiting the fundamental cycle in `τ_add`.
        have hτ'_conn : τ'.Connected := by
          have hadd_conn : τ_add.Connected := hτ_tree.connected.mono le_sup_left
          refine hadd_conn.preconnected.connected_deleteEdges_of_not_isBridge fun hbr ↦ ?_
          let q_yx : τ_add.Walk y x := (treePath τ y x).mapLe le_sup_left
          have hq_path : q_yx.IsPath := (treePath_isPath τ y x).mapLe le_sup_left
          have hsxy_notMem : s(x, y) ∉ q_yx.edges := by
            have hed : q_yx.edges = (treePath τ y x).edges := by
              simp [q_yx, SimpleGraph.Walk.mapLe]
            rw [hed]
            exact fun hm ↦ hxy_τ ((treePath τ y x).adj_of_mem_edges hm)
          have hadj_add : τ_add.Adj x y := by
            change (τ.1 ⊔ SimpleGraph.edge x y).Adj x y
            rw [SimpleGraph.sup_adj]
            exact .inr ((SimpleGraph.edge_adj x y x y).mpr ⟨.inl ⟨rfl, rfl⟩, hxy_g.ne⟩)
          have hcyc : (SimpleGraph.Walk.cons hadj_add q_yx).IsCycle :=
            SimpleGraph.Path.cons_isCycle ⟨q_yx, hq_path⟩ hadj_add hsxy_notMem
          have huv_in_cyc : s(u, v) ∈ (SimpleGraph.Walk.cons hadj_add q_yx).edges := by
            have hed : q_yx.edges = (treePath τ y x).edges := by
              simp [q_yx, SimpleGraph.Walk.mapLe]
            simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, hed,
              ← treePath_reverse τ x y, SimpleGraph.Walk.edges_reverse, List.mem_reverse]
            exact .inr hd_mem
          exact hbr.notMem_edges_of_isCycle hcyc huv_in_cyc
        have hexch : localEdgesIn G τ' hτ'_ind =
            insert e_xy ((localEdgesIn G τ.1 hτ_ind).erase f) := by
          subst hf_eq
          exact localEdgesIn_exchange hτ_ind hxyG huv_τ hne_sym hτ'_ind
        have he_xy_not_erase : e_xy ∉ (localEdgesIn G τ.1 hτ_ind).erase f :=
          fun hm ↦ he_xy_notMem (Finset.mem_of_mem_erase hm)
        have hτ'_card : Nat.card τ'.edgeSet = Nat.card τ.1.edgeSet := by
          rw [← card_localEdgesIn hτ'_ind, hexch, Finset.card_insert_of_notMem he_xy_not_erase,
            Finset.card_erase_add_one hf_mem_τ, card_localEdgesIn hτ_ind]
        have hτ'_tree : τ'.IsTree := by
          rw [SimpleGraph.isTree_iff_connected_and_card, hτ'_card]
          exact ⟨hτ'_conn, (SimpleGraph.isTree_iff_connected_and_card.mp hτ_tree).2⟩
        let τ'_sp : spanningTrees G R := ⟨τ', mem_spanningTrees.mpr ⟨hτ'_ind, hτ'_tree⟩⟩
        have hweight_le : treeWeight τ ≤ treeWeight τ'_sp :=
          hτ_min τ'_sp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ'_le_g⟩)
        have hrank_le : edgeRank f ≤ edgeRank e_xy := by
          have hw₁ : treeWeight τ =
              edgeRank f + ∑ e ∈ (localEdgesIn G τ.1 hτ_ind).erase f, edgeRank e :=
            (Finset.add_sum_erase _ _ hf_mem_τ).symm
          have hw₂ : treeWeight τ'_sp =
              edgeRank e_xy + ∑ e ∈ (localEdgesIn G τ.1 hτ_ind).erase f, edgeRank e := by
            change (∑ e ∈ localEdgesIn G τ' hτ'_ind, edgeRank e) = _
            rw [hexch, Finset.sum_insert he_xy_not_erase]
          omega
        by_contra hnot_lt
        have hf_ne_exy : f ≠ e_xy := fun h ↦ he_xy_notMem (h ▸ hf_mem_τ)
        have hex_lt_f : @LT.lt G.edgeSet ord.toLT e_xy f :=
          @lt_of_le_of_ne G.edgeSet ord.toPartialOrder e_xy f
            ((@not_lt G.edgeSet ord f e_xy).mp hnot_lt) hf_ne_exy.symm
        have hex_mem_A : e_xy ∈ A := by
          rw [mem_localEdgesIn, coe_mk_mem_spannedEdges, inducedGraph_adj]
          exact hxyG
        have hlt_rank := hrank_strict hex_mem_A hex_lt_f
        omega
  -- Uniqueness via the `ord`-minimum edge of the symmetric difference.
  refine ⟨τ, ⟨hτ_le_g, hg_le_μ⟩, fun τ' ⟨hτ'_le_g, hg_le_μ'⟩ ↦ ?_⟩
  by_contra hne
  have hτ'_ind : τ'.1 ≤ inducedGraph G R := (mem_spanningTrees.mp τ'.2).1
  let E₁ := localEdgesIn G τ'.1 hτ'_ind
  let E₂ := localEdgesIn G τ.1 hτ_ind
  have hE_ne : E₁ ≠ E₂ :=
    fun heq ↦ hne (Subtype.ext ((localEdgesIn_inj hτ'_ind hτ_ind).mp heq))
  let D : Finset G.edgeSet := (E₁ \ E₂) ∪ (E₂ \ E₁)
  have hD_ne : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at hempty
    exact hE_ne (Finset.Subset.antisymm hempty.1 hempty.2)
  let e_min : G.edgeSet := @Finset.min' G.edgeSet ord D hD_ne
  have he_mem : e_min ∈ D := @Finset.min'_mem G.edgeSet ord D hD_ne
  have he_min : ∀ f ∈ D, @LE.le G.edgeSet ord.toLE e_min f :=
    fun f hf ↦ @Finset.min'_le G.edgeSet ord D f hf
  rcases Finset.mem_union.mp he_mem with hm₁ | hm₂
  · obtain ⟨hmE₁, hmE₂⟩ := Finset.mem_sdiff.mp hm₁
    exact not_mem_sdiff_minimalTreeGraph hτ'_le_g hg_le_μ
      ((mem_localEdgesIn hτ'_ind).mp hmE₁)
      (mt (mem_localEdgesIn hτ_ind).mpr hmE₂)
      (fun f hf ↦ he_min f (by
        rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff,
          mem_localEdgesIn, mem_localEdgesIn]
        exact hf))
  · obtain ⟨hmE₂, hmE₁⟩ := Finset.mem_sdiff.mp hm₂
    exact not_mem_sdiff_minimalTreeGraph hτ_le_g hg_le_μ'
      ((mem_localEdgesIn hτ_ind).mp hmE₂)
      (mt (mem_localEdgesIn hτ'_ind).mpr hmE₁)
      (fun f hf ↦ he_min f (by
        rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff,
          mem_localEdgesIn, mem_localEdgesIn]
        exact hf.symm))

/-- The **minimal-tree local partition scheme** `\mu_R : \mathcal{T}_{\mathbb{G}|_R} \to
\mathcal{C}_{\mathbb{G}|_R}` on `R : Finset V` induced by a linear order on `G.edgeSet`. -/
noncomputable def minimalTreeLocalScheme {V : Type*} (G : SimpleGraph V)
    [LinearOrder G.edgeSet] (R : Finset V) : LocalPartitionScheme G R :=
  LocalPartitionScheme.ofExistsUnique
    (fun τ ↦ ⟨minimalTreeGraph G τ, minimalTreeGraph_mem_connectedSpanningSubgraphs G τ⟩)
    (fun τ ↦ tree_le_minimalTreeGraph G τ)
    (fun _ hg ↦ existsUnique_spanningTree_minimalTreeGraph G R hg)

/-- Definitional unfolding of `minimalTreeLocalScheme`. -/
theorem minimalTreeLocalScheme_def {V : Type*} (G : SimpleGraph V) [LinearOrder G.edgeSet]
    (R : Finset V) :
    minimalTreeLocalScheme G R =
      LocalPartitionScheme.ofExistsUnique
        (fun τ ↦ ⟨minimalTreeGraph G τ, minimalTreeGraph_mem_connectedSpanningSubgraphs G τ⟩)
        (fun τ ↦ tree_le_minimalTreeGraph G τ)
        (fun _ hg ↦ existsUnique_spanningTree_minimalTreeGraph G R hg) := by rfl

/-- Evaluating `minimalTreeLocalScheme G R` on `τ` yields `minimalTreeGraph G τ`. -/
@[simp, grind =] theorem minimalTreeLocalScheme_apply_coe {V : Type*} (G : SimpleGraph V)
    [LinearOrder G.edgeSet] (R : Finset V) (τ : spanningTrees G R) :
    (minimalTreeLocalScheme G R τ).1 = minimalTreeGraph G τ := by
  rw [minimalTreeLocalScheme_def, LocalPartitionScheme.ofExistsUnique_apply]

/-- The **minimal-tree partition scheme** `\bm{\mu} = \{\mu_R\}_{R \in \mathrm{C}_{\mathbb{V}}}`
in `G` induced by a linear order on `G.edgeSet`. -/
noncomputable def minimalTreeScheme {V : Type*} [Fintype V] (G : SimpleGraph V)
    [LinearOrder G.edgeSet] : PartitionScheme G where
  localScheme R := minimalTreeLocalScheme G R.1

/-- Definitional unfolding of `minimalTreeScheme`. -/
theorem minimalTreeScheme_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [LinearOrder G.edgeSet] :
    minimalTreeScheme G = ⟨fun R ↦ minimalTreeLocalScheme G R.1⟩ := by rfl

/-- On each polymer `R : polymers G`, `minimalTreeScheme G R` is `minimalTreeLocalScheme G R.1`. -/
theorem minimalTreeScheme_localScheme {V : Type*} [Fintype V] (G : SimpleGraph V)
    [LinearOrder G.edgeSet] (R : polymers G) :
    minimalTreeScheme G R = minimalTreeLocalScheme G R.1 := by rfl

/-- Evaluating `minimalTreeScheme G R` on `τ` yields `minimalTreeGraph G τ`. -/
@[simp, grind =] theorem minimalTreeScheme_apply_coe {V : Type*} [Fintype V] (G : SimpleGraph V)
    [LinearOrder G.edgeSet] (R : polymers G) (τ : spanningTrees G R.1) :
    ((minimalTreeScheme G R) τ).1 = minimalTreeGraph G τ := by
  rw [minimalTreeScheme_localScheme, minimalTreeLocalScheme_apply_coe]

/-- Every finite simple graph `G` admits a partition scheme. -/
instance instNonemptyPartitionScheme {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Nonempty (PartitionScheme G) := by
  classical
  have _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let e := Fintype.equivFin G.edgeSet
  let ord : LinearOrder G.edgeSet := LinearOrder.lift' e e.injective
  exact ⟨@minimalTreeScheme V _ G ord⟩

/-! ### 3. Fixed-point characterization and broken-circuit-free forest equivalence -/

/-- **Fixed-point characterization of `minimalTreeGraph`**: `minimalTreeGraph G τ = τ.1` holds if
and only if for every chord `x, y : R` with `G.Adj x.1 y.1` and `¬ τ.1.Adj x y`, the path
`treePath τ x y` contains at least one edge `f` with `⟨s(x.1, y.1), _⟩ ≤ f` under `ord` (so `{x, y}`
is never strictly larger than all edges of `p^\tau_{xy}`). -/
theorem minimalTreeGraph_eq_self_iff {V : Type*} (G : SimpleGraph V)
    [ord : LinearOrder G.edgeSet] {R : Finset V} (τ : spanningTrees G R) :
    minimalTreeGraph G τ = τ.1 ↔
      ∀ (x y : R) (hxy : G.Adj x.1 y.1), ¬ τ.1.Adj x y →
        ∃ f : G.edgeSet,
          (f : Sym2 V) ∈ (treePath τ x y).edges.map (Sym2.map Subtype.val) ∧
            @LE.le G.edgeSet ord.toLE ⟨s(x.1, y.1), G.mem_edgeSet.mpr hxy⟩ f := by
  rw [le_antisymm_iff, and_iff_left (tree_le_minimalTreeGraph G τ), SimpleGraph.le_iff_adj]
  constructor
  · intro hle x y hxy hnadj
    by_contra hno
    have hlt : ∀ f : G.edgeSet,
        (f : Sym2 V) ∈ (treePath τ x y).edges.map (Sym2.map Subtype.val) →
          @LT.lt G.edgeSet ord.toLT f ⟨s(x.1, y.1), G.mem_edgeSet.mpr hxy⟩ :=
      fun f hf ↦ (@not_le G.edgeSet ord _ _).mp fun hfle ↦ hno ⟨f, hf, hfle⟩
    exact hnadj (@hle x y (.inr ⟨hxy, hnadj, hlt⟩))
  · intro hcond x y hadj
    rcases (minimalTreeGraph_adj G).mp hadj with hτ | ⟨hxy, hnadj, hmax⟩
    · exact hτ
    · obtain ⟨f, hf_mem, hf_le⟩ := hcond x y hxy hnadj
      exact False.elim ((@not_le G.edgeSet ord _ _).mpr (hmax f hf_mem) hf_le)

/-- `minimalTreeChords G τ = ∅` characterizes fixed points `minimalTreeGraph G τ = τ.1`. -/
theorem minimalTreeChords_eq_empty_iff {V : Type*} (G : SimpleGraph V)
    [LinearOrder G.edgeSet] {R : Finset V} (τ : spanningTrees G R) :
    minimalTreeChords G τ = ∅ ↔ minimalTreeGraph G τ = τ.1 := by
  rw [← spannedEdges_inj, spannedEdges_minimalTreeGraph_eq_disjUnion]
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  ext e
  simp only [Finset.notMem_empty, iff_false]
  intro hm
  have hmem : e ∈ (spannedEdges τ.1).disjUnion (minimalTreeChords G τ)
      (disjoint_spannedEdges_minimalTreeChords G τ) := Finset.mem_disjUnion.mpr (.inr hm)
  rw [h] at hmem
  exact Finset.disjoint_left.mp (disjoint_spannedEdges_minimalTreeChords G τ) hmem hm

private lemma support_induce_walk_coe {V : Type*} {H : SimpleGraph V} {R : Finset V} :
    ∀ {u v : V} (p : H.Walk u v) (hp : ∀ x ∈ p.support, x ∈ (R : Set V)),
      (p.induce (R : Set V) hp).support.map Subtype.val = p.support
  | _, _, .nil, _ => rfl
  | _, _, .cons hadj q, hp => by
      simp only [SimpleGraph.Walk.induce_cons, SimpleGraph.Walk.support_cons, List.map_cons]
      exact congrArg _ (support_induce_walk_coe q fun x hx ↦
        hp x (SimpleGraph.Walk.support_subset_support_cons q hadj hx))

private lemma edges_induce_walk_coe {V : Type*} {H : SimpleGraph V} {R : Finset V} :
    ∀ {u v : V} (p : H.Walk u v) (hp : ∀ x ∈ p.support, x ∈ (R : Set V)),
      (p.induce (R : Set V) hp).edges.map (Sym2.map Subtype.val) = p.edges
  | _, _, .nil, _ => rfl
  | _, _, .cons hadj q, hp => by
      simp only [SimpleGraph.Walk.induce_cons, SimpleGraph.Walk.edges_cons, List.map_cons,
        Sym2.map_mk]
      exact congrArg _ (edges_induce_walk_coe q fun x hx ↦
        hp x (SimpleGraph.Walk.support_subset_support_cons q hadj hx))

/-- Extract a simple path `P : G.Walk b a` whose edge set equals `B` from a broken circuit `B`
obtained by removing its maximum edge `e_max = s(a, b)`. -/
private lemma exists_path_of_isBrokenCircuit {V : Type*} {G : SimpleGraph V}
    {B C : Finset (Sym2 V)} (hC : IsSimpleCircuit G C) {a b : V}
    (heC : s(a, b) ∈ C)
    (hBC : ∀ x, x ∈ B ↔ x ∈ C ∧ x ≠ s(a, b)) :
    ∃ P : G.Walk b a, P.IsPath ∧ s(a, b) ∉ P.edges ∧
      (∀ x ∈ P.edges, x ∈ B) ∧ (∀ x ∈ P.edges, x ∈ C ∧ x ≠ s(a, b)) := by
  classical
  obtain ⟨v₀, w, hw_cyc, hwC⟩ := isSimpleCircuit_iff.mp hC
  have hsab_w : s(a, b) ∈ w.edges := (hwC s(a, b)).mp heC
  have ha_supp : a ∈ w.support := w.fst_mem_support_of_mem_edges hsab_w
  let w₁ : G.Walk a a := w.rotate a ha_supp
  have hw₁_cyc : w₁.IsCycle := hw_cyc.rotate ha_supp
  have hw₁_edges : ∀ x, x ∈ w₁.edges ↔ x ∈ w.edges :=
    fun x ↦ (w.rotate_edges a ha_supp).mem_iff
  have hsab_w₁ : s(a, b) ∈ w₁.edges := (hw₁_edges _).mpr hsab_w
  have hb_nbhd : b ∈ w₁.toSubgraph.neighborSet a :=
    w₁.adj_toSubgraph_iff_mem_edges.mpr hsab_w₁
  rw [hw₁_cyc.neighborSet_toSubgraph_endpoint] at hb_nbhd
  have hex_w₂ : ∃ w₂ : G.Walk a a, w₂.IsCycle ∧ w₂.snd = b ∧
      ∀ x, x ∈ w₂.edges ↔ x ∈ C := by
    rcases Set.mem_insert_iff.mp hb_nbhd with hb_snd | hb_pen
    · exact ⟨w₁, hw₁_cyc, hb_snd.symm, fun x ↦ (hw₁_edges x).trans (hwC x).symm⟩
    · rw [Set.mem_singleton_iff, SimpleGraph.Walk.penultimate,
        ← SimpleGraph.Walk.getVert_reverse] at hb_pen
      refine ⟨w₁.reverse, hw₁_cyc.reverse, hb_pen.symm, fun x ↦ ?_⟩
      rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, hw₁_edges, hwC]
  obtain ⟨w₂, hw₂_cyc, hw₂_snd, hw₂C⟩ := hex_w₂
  cases w₂ with
  | nil => exact False.elim (hw₂_cyc.not_nil SimpleGraph.Walk.Nil.nil)
  | @cons _ u _ hadj_au P =>
    rw [SimpleGraph.Walk.snd_cons] at hw₂_snd
    subst u
    obtain ⟨hP_path, hsab_notMem⟩ := (SimpleGraph.Walk.cons_isCycle_iff P hadj_au).mp hw₂_cyc
    have hP_sub : ∀ x ∈ P.edges, x ∈ C ∧ x ≠ s(a, b) := fun x hx ↦
      ⟨(hw₂C x).mp (List.mem_cons_of_mem _ hx), fun hxeq ↦ hsab_notMem (hxeq ▸ hx)⟩
    exact ⟨P, hP_path, hsab_notMem, fun x hx ↦ (hBC x).mpr (hP_sub x hx), hP_sub⟩

/-- **Equivalence of minimal-tree scheme-free forests and Whitney broken-circuit-free forests**:
`\mathcal{F}^{\bm{\mu}}_{\mathbb{G}} = \mathcal{F}^*_{\mathbb{G}}`. -/
theorem schemeFreeForests_minimalTreeScheme_eq_brokenCircuitFreeForests
    {V : Type*} [Fintype V] (G : SimpleGraph V) [LinearOrder G.edgeSet] :
    schemeFreeForests G (minimalTreeScheme G) = brokenCircuitFreeForests G := by
  classical
  let ord : LinearOrder G.edgeSet := inferInstance
  ext F
  rw [mem_schemeFreeForests_iff, mem_brokenCircuitFreeForests G]
  constructor
  · rintro ⟨hF, hfixed⟩
    refine ⟨hF, fun ⟨B, hB, hBF⟩ ↦ ?_⟩
    obtain ⟨C, hC, e_max, heC, he_max, hBC⟩ := (isBrokenCircuit_iff G).mp hB
    obtain ⟨e_val, he_edge⟩ := e_max
    induction e_val with | h a b =>
      have habG : G.Adj a b := G.mem_edgeSet.mp he_edge
      obtain ⟨P, hP_path, hsab_notMem, hP_B, hP_Cne⟩ :=
        exists_path_of_isBrokenCircuit hC heC hBC
      let H := spanningGraphOfEdges F
      have hP_in_H : ∀ x ∈ P.edges, x ∈ H.edgeSet := by
        intro x hx
        have hxF : x ∈ F := hBF (hP_B x hx)
        have hxG : x ∈ G.edgeSet := P.edges_subset_edgeSet hx
        induction x with | h u v =>
          exact H.mem_edgeSet.mpr (spanningGraphOfEdges_adj.mpr
            ⟨hxF, (G.mem_edgeSet.mp hxG).ne⟩)
      let PF : H.Walk b a := P.transfer H hP_in_H
      have hPF_path : PF.IsPath := hP_path.transfer hP_in_H
      have hPF_edges : PF.edges = P.edges := SimpleGraph.Walk.edges_transfer P hP_in_H
      let c : H.ConnectedComponent := H.connectedComponentMk b
      let R : Finset V := (Set.toFinite c.supp).toFinset
      have hbR : b ∈ R := (Set.toFinite c.supp).mem_toFinset.mpr rfl
      have haR : a ∈ R := (Set.toFinite c.supp).mem_toFinset.mpr
        (SimpleGraph.ConnectedComponent.sound PF.reachable.symm)
      have hR_mem : R ∈ nontrivialComponentSets F := mem_nontrivialComponentSets.mpr
        ⟨Finset.one_lt_card.mpr ⟨a, haR, b, hbR, habG.ne⟩, c,
          (Set.toFinite c.supp).coe_toFinset⟩
      have hsupp_R : ∀ z ∈ PF.support, z ∈ (R : Set V) := by
        intro z hz
        rw [(Set.toFinite c.supp).coe_toFinset]
        exact SimpleGraph.ConnectedComponent.sound
          (PF.reachable_of_mem_support PF.start_mem_support hz).symm
      let τ_R : spanningTrees G R :=
        ⟨inducedGraph H R, inducedGraph_mem_spanningTrees_of_mem_nontrivialComponentSets hF hR_mem⟩
      let PR : τ_R.1.Walk ⟨b, hbR⟩ ⟨a, haR⟩ := PF.induce (R : Set V) hsupp_R
      have hPR_supp : PR.support.map Subtype.val = PF.support :=
        support_induce_walk_coe PF hsupp_R
      have hPR_edges : PR.edges.map (Sym2.map Subtype.val) = P.edges :=
        (edges_induce_walk_coe PF hsupp_R).trans hPF_edges
      have hPR_path : PR.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        exact List.Nodup.of_map Subtype.val (hPR_supp.symm ▸ hPF_path.support_nodup)
      have hPR_eq : PR = treePath τ_R ⟨b, hbR⟩ ⟨a, haR⟩ := eq_treePath_of_isPath hPR_path
      have hnadj_ba : ¬ τ_R.1.Adj ⟨b, hbR⟩ ⟨a, haR⟩ := by
        intro hadj_ba
        have hadj_ab_H : H.Adj a b := (inducedGraph_adj.mp hadj_ba).symm
        have hcyc_H : (SimpleGraph.Walk.cons hadj_ab_H PF).IsCycle :=
          SimpleGraph.Path.cons_isCycle ⟨PF, hPF_path⟩ hadj_ab_H (hPF_edges ▸ hsab_notMem)
        exact (mem_forests_iff_isAcyclic.mp hF).2 (SimpleGraph.Walk.cons hadj_ab_H PF) hcyc_H
      have hμ_eq : minimalTreeGraph G τ_R = τ_R.1 := by
        have hf := hfixed R hR_mem
        rwa [minimalTreeScheme_apply_coe] at hf
      obtain ⟨f, hf_mem, hf_le⟩ :=
        (minimalTreeGraph_eq_self_iff G τ_R).mp hμ_eq ⟨b, hbR⟩ ⟨a, haR⟩ habG.symm hnadj_ba
      rw [← hPR_eq, hPR_edges] at hf_mem
      obtain ⟨hfC, hf_ne⟩ := hP_Cne (f : Sym2 V) hf_mem
      have he_eq : (⟨s(b, a), G.mem_edgeSet.mpr habG.symm⟩ : G.edgeSet) = ⟨s(a, b), he_edge⟩ :=
        Subtype.ext Sym2.eq_swap
      rw [he_eq] at hf_le
      have hf_le_max : @LE.le G.edgeSet ord.toLE f ⟨s(a, b), he_edge⟩ := he_max f hfC
      have hf_eq_max : f = ⟨s(a, b), he_edge⟩ :=
        @le_antisymm G.edgeSet ord.toPartialOrder f _ hf_le_max hf_le
      exact hf_ne (congrArg Subtype.val hf_eq_max)
  · rintro ⟨hF, hno⟩
    refine ⟨hF, fun R hR ↦ ?_⟩
    rw [minimalTreeScheme_apply_coe, minimalTreeGraph_eq_self_iff]
    let τ_R : spanningTrees G R :=
      ⟨inducedGraph (spanningGraphOfEdges F) R,
        inducedGraph_mem_spanningTrees_of_mem_nontrivialComponentSets hF hR⟩
    intro x y hxyG hnadj
    by_contra hnot_ex
    let e_xy : G.edgeSet := ⟨s(x.1, y.1), G.mem_edgeSet.mpr hxyG⟩
    have hlt_all : ∀ f : G.edgeSet,
        (f : Sym2 V) ∈ (treePath τ_R x y).edges.map (Sym2.map Subtype.val) →
          @LT.lt G.edgeSet ord.toLT f e_xy :=
      fun f hf ↦ (@not_le G.edgeSet ord _ _).mp fun hfle ↦ hnot_ex ⟨f, hf, hfle⟩
    let φ : τ_R.1 →g G :=
      (SimpleGraph.Embedding.induce (R : Set V)).toHom.comp
        (SimpleGraph.Hom.ofLE (mem_spanningTrees.mp τ_R.2).1)
    have hφ_inj : Function.Injective φ := Subtype.val_injective
    let q_yx : G.Walk y.1 x.1 := (treePath τ_R y x).map φ
    have hq_path : q_yx.IsPath := (treePath_isPath τ_R y x).map hφ_inj
    have hq_edges : q_yx.edges = (treePath τ_R y x).edges.map (Sym2.map Subtype.val) :=
      SimpleGraph.Walk.edges_map φ (treePath τ_R y x)
    have hsxy_notMem : s(x.1, y.1) ∉ q_yx.edges := by
      rw [hq_edges]
      intro hm
      obtain ⟨d, hd, hd_eq⟩ := List.mem_map.mp hm
      have hd_xy : d = s(x, y) := Sym2.map.injective Subtype.val_injective hd_eq
      exact hnadj ((treePath τ_R y x).adj_of_mem_edges (hd_xy ▸ hd))
    let w : G.Walk x.1 x.1 := .cons hxyG q_yx
    have hw_cyc : w.IsCycle := SimpleGraph.Path.cons_isCycle ⟨q_yx, hq_path⟩ hxyG hsxy_notMem
    let C : Finset (Sym2 V) := w.edges.toFinset
    have hC : IsSimpleCircuit G C :=
      isSimpleCircuit_iff.mpr ⟨x.1, w, hw_cyc, fun _ ↦ List.mem_toFinset⟩
    have he_xy_C : (e_xy : Sym2 V) ∈ C := by simp [C, w, e_xy]
    have he_xy_max : ∀ e' : G.edgeSet, (e' : Sym2 V) ∈ C → @LE.le G.edgeSet ord.toLE e' e_xy := by
      intro e' he'
      have hmem_w : (e' : Sym2 V) ∈ s(x.1, y.1) :: q_yx.edges := List.mem_toFinset.mp he'
      rcases List.mem_cons.mp hmem_w with heq | hmem_q
      · have he'_eq : e' = e_xy := Subtype.ext heq
        exact he'_eq ▸ ord.le_refl e_xy
      · rw [hq_edges, ← mem_lifted_treePath_edges_symm τ_R x y] at hmem_q
        exact @le_of_lt G.edgeSet ord.toPreorder e' e_xy (hlt_all e' hmem_q)
    let B : Finset (Sym2 V) := C.erase (e_xy : Sym2 V)
    have hB : IsBrokenCircuit G B :=
      (isBrokenCircuit_iff G).mpr ⟨C, hC, e_xy, he_xy_C, he_xy_max,
        fun z ↦ by rw [Finset.mem_erase, and_comm]⟩
    have hBF : B ⊆ F := by
      intro z hz
      obtain ⟨hz_ne, hzC⟩ := Finset.mem_erase.mp hz
      have hmem_w : z ∈ s(x.1, y.1) :: q_yx.edges := List.mem_toFinset.mp hzC
      rcases List.mem_cons.mp hmem_w with heq | hmem_q
      · exact False.elim (hz_ne heq)
      · rw [hq_edges] at hmem_q
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hmem_q
        induction d with | h u v =>
          have huv : τ_R.1.Adj u v := (treePath τ_R y x).adj_of_mem_edges hd
          exact (spanningGraphOfEdges_adj.mp (inducedGraph_adj.mp huv)).1
    exact hno ⟨B, hB, hBF⟩

/-- Membership equivalence between `schemeFreeForests G (minimalTreeScheme G)` and
`brokenCircuitFreeForests G`. -/
theorem mem_schemeFreeForests_minimalTreeScheme_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [LinearOrder G.edgeSet] {F : Finset (Sym2 V)} :
    F ∈ schemeFreeForests G (minimalTreeScheme G) ↔ F ∈ brokenCircuitFreeForests G := by
  rw [schemeFreeForests_minimalTreeScheme_eq_brokenCircuitFreeForests]

/-- Any sum over `schemeFreeForests G (minimalTreeScheme G)` coincides term by term with the
corresponding sum over `brokenCircuitFreeForests G`. -/
theorem sum_schemeFreeForests_minimalTreeScheme_eq {V M : Type*} [Fintype V] [AddCommMonoid M]
    (G : SimpleGraph V) [LinearOrder G.edgeSet] (f : Finset (Sym2 V) → M) :
    ∑ F ∈ schemeFreeForests G (minimalTreeScheme G), f F =
      ∑ F ∈ brokenCircuitFreeForests G, f F := by
  rw [schemeFreeForests_minimalTreeScheme_eq_brokenCircuitFreeForests]

end Papers.arxiv_2407_04035
