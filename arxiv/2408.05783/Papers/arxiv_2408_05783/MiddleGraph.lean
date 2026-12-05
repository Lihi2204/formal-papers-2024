module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Behtoei, Rozhin Zarifian, "Exact double
   domination in subdivision, Mycielskian and middle graphs", arXiv:2408.05783,
   https://arxiv.org/abs/2408.05783v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Behtoei and Rozhin Zarifian,
"Exact double domination in subdivision, Mycielskian and middle graphs",
arXiv:2408.05783 (v1), https://arxiv.org/abs/2408.05783v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2408_05783/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Papers.arxiv_2408_05783.ExactDoubleDomination

/-!
# Middle Graphs and Exact Double Domination

Formalization of the middle graph $M(G)$ of a simple graph $G$, its structural properties
(Hamada–Yoshimura intersection-graph characterization, induced line-graph embedding, order and
size formulas, isomorphism functoriality, original-vertex independence and isolated-vertex
correspondence), and the non-existence of exact doubly dominating sets in $M(G)$, following the
middle-graph portion of Section 2 (`main.tex`, lines 330–393) of Ali Behtoei and Rozhin
Zarifian, *Exact double domination in subdivision, Mycielskian and middle graphs*
(arXiv:2408.05783v1).

## Main declarations

- **Middle graph construction and structural properties**:
  - Definition, adjacency API, and decidability:
    `Papers.arxiv_2408_05783.middleGraph`,
    `Papers.arxiv_2408_05783.middleGraph_def`,
    `Papers.arxiv_2408_05783.middleGraph_adj_inl_inl`,
    `Papers.arxiv_2408_05783.middleGraph_adj_inl_inr`,
    `Papers.arxiv_2408_05783.middleGraph_adj_inr_inl`,
    `Papers.arxiv_2408_05783.middleGraph_adj_inr_inr`,
    `Papers.arxiv_2408_05783.instDecidableRelMiddleGraphAdj`.
  - Hamada–Yoshimura intersection-graph characterization:
    `Papers.arxiv_2408_05783.middleGraphSupport`,
    `Papers.arxiv_2408_05783.middleGraph_adj_iff_nonempty_inter`.
  - Induced line-graph embedding:
    `Papers.arxiv_2408_05783.middleGraphLineGraphEmbedding`,
    `Papers.arxiv_2408_05783.isIndContained_lineGraph_middleGraph`.
  - Order, edge-set decomposition, and size formulas:
    `Papers.arxiv_2408_05783.natCard_middleGraph_verts`,
    `Papers.arxiv_2408_05783.card_middleGraph_verts`,
    `Papers.arxiv_2408_05783.edgeSet_middleGraph`,
    `Papers.arxiv_2408_05783.ncard_edgeSet_middleGraph`,
    `Papers.arxiv_2408_05783.card_edgeFinset_middleGraph`.
  - Isomorphism, independence, clique, and isolated-vertex API:
    `Papers.arxiv_2408_05783.middleGraphIso`,
    `Papers.arxiv_2408_05783.middleGraphIso_inl`,
    `Papers.arxiv_2408_05783.middleGraphIso_inr`,
    `Papers.arxiv_2408_05783.isIndepSet_range_inl_middleGraph`,
    `Papers.arxiv_2408_05783.isClique_range_inl_compl_middleGraph`,
    `Papers.arxiv_2408_05783.isIsolated_middleGraph_inl_iff`,
    `Papers.arxiv_2408_05783.compl_middleGraph_adj_inr_inr_iff`.
- **Non-existence of exact doubly dominating sets in $M(G)$**:
  - `Papers.arxiv_2408_05783.not_isExactDoubleDominatingSet_middleGraph`,
    `Papers.arxiv_2408_05783.not_exists_isExactDoubleDominatingSet_middleGraph`.

## Source correspondence

- Middle graph definition, intersection-graph characterization, induced line graph, and order/size
  formulas (`main.tex`, lines 330–336 and `\label{middle}`, lines 340–375):
  `middleGraph`, `middleGraphSupport`, `middleGraph_adj_iff_nonempty_inter`,
  `middleGraphLineGraphEmbedding`, `isIndContained_lineGraph_middleGraph`,
  `natCard_middleGraph_verts`, `card_middleGraph_verts`, `edgeSet_middleGraph`,
  `ncard_edgeSet_middleGraph`, `card_edgeFinset_middleGraph`.
- Non-existence of exact doubly dominating sets in $M(G)$ (`main.tex`, lines 380–393):
  `not_isExactDoubleDominatingSet_middleGraph`,
  `not_exists_isExactDoubleDominatingSet_middleGraph`.

## Formalization Notes

None. Following the paper's global convention that graphs are finite simple nonempty graphs
(`main.tex`, line 76), `[Nonempty V]` excludes the degenerate empty vertex type on which `∅`
vacuously satisfies `∀ v, (closedNeighborSet v ∩ ∅).encard = 2`.
-/

@[expose] public section

namespace Papers.arxiv_2408_05783

open SimpleGraph

/-! ### 1. Middle Graph Definition and Basic Adjacency API -/

section Basic

variable {V W : Type*}

/-- The **middle graph** $M(G)$ of a simple graph `G` on `V`, with vertex type `V ⊕ G.edgeSet`.
Original vertices `Sum.inl v` form an independent set, an original vertex `Sum.inl v` is adjacent
to an edge-vertex `Sum.inr e` if and only if `v ∈ (e : Sym2 V)`, and two edge-vertices
`Sum.inr e₁` and `Sum.inr e₂` are adjacent if and only if `G.lineGraph.Adj e₁ e₂` (they represent
distinct edges of `G` sharing a common vertex). -/
def middleGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj a b :=
    match a, b with
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V)
    | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 V)
    | Sum.inr e₁, Sum.inr e₂ => G.lineGraph.Adj e₁ e₂
  symm.symm a b h := by
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact h.symm
  loopless.irrefl a h := by
    cases a
    · exact h
    · exact G.lineGraph.loopless.irrefl _ h

lemma middleGraph_def (G : SimpleGraph V) (a b : V ⊕ G.edgeSet) :
    (middleGraph G).Adj a b =
      match a, b with
      | Sum.inl _, Sum.inl _ => False
      | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V)
      | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 V)
      | Sum.inr e₁, Sum.inr e₂ => G.lineGraph.Adj e₁ e₂ := rfl

@[simp]
lemma middleGraph_adj_inl_inl (G : SimpleGraph V) (u v : V) :
    ¬ (middleGraph G).Adj (Sum.inl u) (Sum.inl v) := id

@[simp, grind =]
lemma middleGraph_adj_inl_inr (G : SimpleGraph V) (v : V) (e : G.edgeSet) :
    (middleGraph G).Adj (Sum.inl v) (Sum.inr e) ↔ v ∈ (e : Sym2 V) := Iff.rfl

@[simp, grind =]
lemma middleGraph_adj_inr_inl (G : SimpleGraph V) (e : G.edgeSet) (v : V) :
    (middleGraph G).Adj (Sum.inr e) (Sum.inl v) ↔ v ∈ (e : Sym2 V) := Iff.rfl

@[simp, grind =]
lemma middleGraph_adj_inr_inr (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    (middleGraph G).Adj (Sum.inr e₁) (Sum.inr e₂) ↔ G.lineGraph.Adj e₁ e₂ := Iff.rfl

/-- Decidability of adjacency in the middle graph `middleGraph G` when vertex equality is
decidable. -/
instance instDecidableRelMiddleGraphAdj [DecidableEq V] (G : SimpleGraph V) :
    DecidableRel (middleGraph G).Adj
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inl v, Sum.inr e => inferInstanceAs (Decidable (v ∈ (e : Sym2 V)))
  | Sum.inr e, Sum.inl v => inferInstanceAs (Decidable (v ∈ (e : Sym2 V)))
  | Sum.inr e₁, Sum.inr e₂ =>
    let hsub : Decidable (e₁ ≠ e₂ ∧ ∃ v, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) :=
      Quot.recOnSubsingleton
        (motive := fun x ↦ Decidable (e₁ ≠ e₂ ∧ ∃ v, v ∈ x ∧ v ∈ (e₂ : Sym2 V)))
        (e₁ : Sym2 V) fun (a, b) ↦
          decidable_of_iff (e₁ ≠ e₂ ∧ (a ∈ (e₂ : Sym2 V) ∨ b ∈ (e₂ : Sym2 V)))
            ⟨fun ⟨hne, h⟩ ↦ ⟨hne, h.elim (fun ha ↦ ⟨a, Sym2.mem_mk_left a b, ha⟩)
                fun hb ↦ ⟨b, Sym2.mem_mk_right a b, hb⟩⟩,
              fun ⟨hne, _, hv, hvy⟩ ↦ ⟨hne, (Sym2.mem_iff.mp hv).elim (fun h ↦ Or.inl (h ▸ hvy))
                fun h ↦ Or.inr (h ▸ hvy)⟩⟩
    @decidable_of_iff _ _ lineGraph_adj_iff_exists.symm hsub

/-! ### 2. Intersection-Graph Characterization and Induced Line Graph -/

/-- The support subset in `V` associated to each vertex of `middleGraph G`: singleton `{v}` for an
original vertex `Sum.inl v` and the two-element endpoint set `(e : Set V)` for an edge-vertex
`Sum.inr e`. -/
def middleGraphSupport (G : SimpleGraph V) : V ⊕ G.edgeSet → Set V
  | Sum.inl v => {v}
  | Sum.inr e => ((e : Sym2 V) : Set V)

lemma middleGraphSupport_def (G : SimpleGraph V) (a : V ⊕ G.edgeSet) :
    middleGraphSupport G a =
      match a with
      | Sum.inl v => {v}
      | Sum.inr e => ((e : Sym2 V) : Set V) := rfl

@[simp, grind =]
lemma middleGraphSupport_inl (G : SimpleGraph V) (v : V) :
    middleGraphSupport G (Sum.inl v) = {v} := rfl

@[simp, grind =]
lemma middleGraphSupport_inr (G : SimpleGraph V) (e : G.edgeSet) :
    middleGraphSupport G (Sum.inr e) = ((e : Sym2 V) : Set V) := rfl

/-- Hamada–Yoshimura intersection-graph characterization of the middle graph: two vertices of
`middleGraph G` are adjacent if and only if they are distinct and their vertex supports in `V`
have nonempty intersection. -/
theorem middleGraph_adj_iff_nonempty_inter (G : SimpleGraph V) (a b : V ⊕ G.edgeSet) :
    (middleGraph G).Adj a b ↔
      a ≠ b ∧ (middleGraphSupport G a ∩ middleGraphSupport G b).Nonempty := by
  cases a with
  | inl u =>
    cases b with
    | inl v =>
      simp only [middleGraph_adj_inl_inl, ne_eq, Sum.inl.injEq, middleGraphSupport_inl,
        Set.singleton_inter_nonempty, false_iff, not_and]
      exact fun hne heq ↦ hne heq
    | inr e =>
      simp
  | inr e =>
    cases b with
    | inl v =>
      simp
    | inr e' =>
      simp [lineGraph]

/-- Canonical graph embedding of the line graph `G.lineGraph` into the middle graph
`middleGraph G` as the induced subgraph on `Set.range Sum.inr`. -/
def middleGraphLineGraphEmbedding (G : SimpleGraph V) : G.lineGraph ↪g middleGraph G where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := Iff.rfl

@[simp, grind =]
lemma middleGraphLineGraphEmbedding_apply (G : SimpleGraph V) (e : G.edgeSet) :
    middleGraphLineGraphEmbedding G e = Sum.inr e := rfl

/-- The middle graph `middleGraph G` contains the line graph `G.lineGraph` as an induced
subgraph. -/
theorem isIndContained_lineGraph_middleGraph (G : SimpleGraph V) :
    G.lineGraph ⊴ middleGraph G :=
  ⟨middleGraphLineGraphEmbedding G⟩

/-! ### 3. Isomorphism, Independence, Clique, and Isolated-Vertex Properties -/

/-- Lift a graph isomorphism `G ≃g H` to an isomorphism `middleGraph G ≃g middleGraph H` between
their middle graphs. -/
def middleGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    middleGraph G ≃g middleGraph H where
  toEquiv := Equiv.sumCongr f.toEquiv f.lineGraph.toEquiv
  map_rel_iff' {a b} := by
    cases a with
    | inl v =>
      cases b with
      | inl u => simp
      | inr e =>
        change f v ∈ ((f.lineGraph e : H.edgeSet) : Sym2 W) ↔ v ∈ (e : Sym2 V)
        have hval : ((f.lineGraph e : H.edgeSet) : Sym2 W) = (e : Sym2 V).map f := rfl
        rw [hval, Sym2.mem_map]
        exact ⟨fun ⟨w, hw, hfw⟩ ↦ f.injective hfw ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
    | inr e =>
      cases b with
      | inl v =>
        change f v ∈ ((f.lineGraph e : H.edgeSet) : Sym2 W) ↔ v ∈ (e : Sym2 V)
        have hval : ((f.lineGraph e : H.edgeSet) : Sym2 W) = (e : Sym2 V).map f := rfl
        rw [hval, Sym2.mem_map]
        exact ⟨fun ⟨w, hw, hfw⟩ ↦ f.injective hfw ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
      | inr e' =>
        exact f.lineGraph.map_rel_iff

@[simp, grind =]
lemma middleGraphIso_inl {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (v : V) :
    middleGraphIso f (Sum.inl v) = Sum.inl (f v) := rfl

@[simp, grind =]
lemma middleGraphIso_inr {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (e : G.edgeSet) :
    middleGraphIso f (Sum.inr e) = Sum.inr (f.lineGraph e) := rfl

/-- The original vertices `Set.range Sum.inl` form an independent set in `middleGraph G`. -/
theorem isIndepSet_range_inl_middleGraph (G : SimpleGraph V) :
    (middleGraph G).IsIndepSet (Set.range Sum.inl) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _ hadj
  exact hadj

/-- The original vertices `Set.range Sum.inl` form a clique in the complement middle graph
`(middleGraph G)ᶜ`. -/
theorem isClique_range_inl_compl_middleGraph (G : SimpleGraph V) :
    (middleGraph G)ᶜ.IsClique (Set.range Sum.inl) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
  simp [hne]

/-- An original vertex `Sum.inl v` is isolated in `middleGraph G` if and only if `v` is isolated
in `G`. -/
@[simp, grind =]
theorem isIsolated_middleGraph_inl_iff (G : SimpleGraph V) (v : V) :
    (middleGraph G).IsIsolated (Sum.inl v) ↔ G.IsIsolated v := by
  rw [IsIsolated, G.isIsolated_iff_forall_edgeSet_notMem]
  refine ⟨fun h e he ↦ h (Sum.inr ⟨e, he⟩), fun h x ↦ ?_⟩
  cases x with
  | inl u => simp
  | inr e => exact h e.1 e.2

/-- Two edge-vertices `Sum.inr e₁` and `Sum.inr e₂` are adjacent in the complement middle graph
`(middleGraph G)ᶜ` if and only if the edges `e₁` and `e₂` are vertex-disjoint in `G`. -/
theorem compl_middleGraph_adj_inr_inr_iff (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    (middleGraph G)ᶜ.Adj (Sum.inr e₁) (Sum.inr e₂) ↔
      Disjoint ((e₁ : Sym2 V) : Set V) ((e₂ : Sym2 V) : Set V) := by
  rw [compl_adj, ne_eq, Sum.inr.injEq, middleGraph_adj_inr_inr, lineGraph_adj_iff_exists,
    Set.disjoint_left]
  refine ⟨fun ⟨hne, hnot⟩ v hv₁ hv₂ ↦ hnot ⟨hne, v, hv₁, hv₂⟩, fun hdisj ↦ ⟨?_, ?_⟩⟩
  · rintro rfl
    rcases e₁ with ⟨e_val, _⟩
    induction e_val with | h a b =>
    exact hdisj (Sym2.mem_mk_left a b) (Sym2.mem_mk_left a b)
  · rintro ⟨_, v, hv₁, hv₂⟩
    exact hdisj hv₁ hv₂

/-! ### 4. Order, Edge-Set Decomposition, and Size Formulas -/

/-- Explicit decomposition of the edge set of `middleGraph G` into vertex-edge incidence pairs and
the embedded edge set of `G.lineGraph`. -/
theorem edgeSet_middleGraph (G : SimpleGraph V) :
    (middleGraph G).edgeSet =
      {m | ∃ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) ∧ m = s(Sum.inl v, Sum.inr e)} ∪
        Sym2.map Sum.inr '' G.lineGraph.edgeSet := by
  ext m
  induction m with | h a b =>
  simp only [mem_edgeSet, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image]
  cases a with
  | inl v =>
    cases b with
    | inl u =>
      simp only [middleGraph_adj_inl_inl, Sym2.eq_iff, reduceCtorEq, and_false, false_and,
        or_self, exists_false, false_or, false_iff]
      rintro ⟨d, _, hd⟩
      induction d with | h e₁ e₂ =>
      simp at hd
    | inr e =>
      refine ⟨fun hv ↦ Or.inl ⟨e, v, hv, rfl⟩, fun h ↦ ?_⟩
      rcases h with ⟨e', v', hv', heq⟩ | ⟨d, _, hd⟩
      · rcases Sym2.eq_iff.mp heq.symm with ⟨hv_eq, he_eq⟩ | ⟨hbad, _⟩
        · cases hv_eq; cases he_eq; exact hv'
        · cases hbad
      · induction d with | h e₁ e₂ =>
        simp at hd
  | inr e =>
    cases b with
    | inl v =>
      refine ⟨fun hv ↦ Or.inl ⟨e, v, hv, Sym2.eq_swap⟩, fun h ↦ ?_⟩
      rcases h with ⟨e', v', hv', heq⟩ | ⟨d, _, hd⟩
      · rcases Sym2.eq_iff.mp heq.symm with ⟨hbad, _⟩ | ⟨hv_eq, he_eq⟩
        · cases hbad
        · cases hv_eq; cases he_eq; exact hv'
      · induction d with | h e₁ e₂ =>
        simp at hd
    | inr e' =>
      refine ⟨fun hadj ↦ Or.inr ⟨s(e, e'), hadj, rfl⟩, fun h ↦ ?_⟩
      rcases h with ⟨e₀, v₀, _, heq⟩ | ⟨d, hd, hmap⟩
      · rcases Sym2.eq_iff.mp heq with ⟨hbad, _⟩ | ⟨_, hbad⟩ <;> cases hbad
      · have hinj := Sym2.map.injective (Sum.inr_injective (α := V) (β := G.edgeSet))
        have hdeq : d = s(e, e') := hinj hmap
        rw [hdeq] at hd
        exact hd

/-- Order formula for the middle graph `middleGraph G`: `|V(M(G))| = |V(G)| + |E(G)|`. -/
theorem natCard_middleGraph_verts [Fintype V] (G : SimpleGraph V) :
    Nat.card (V ⊕ G.edgeSet) = Fintype.card V + G.edgeSet.ncard := by
  rw [Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- `Fintype.card` order formula for the middle graph `middleGraph G` in terms of `edgeFinset`. -/
theorem card_middleGraph_verts [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    Fintype.card (V ⊕ G.edgeSet) = Fintype.card V + G.edgeFinset.card := by
  rw [Fintype.card_sum, edgeFinset_card]

/-- Size formula for the middle graph `middleGraph G` of a finite graph:
$|E(M(G))| = 2 |E(G)| + |E(L(G))|$. -/
theorem ncard_edgeSet_middleGraph [Finite V] (G : SimpleGraph V) :
    (middleGraph G).edgeSet.ncard = 2 * G.edgeSet.ncard + G.lineGraph.edgeSet.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let f : (Σ e : G.edgeSet, {v : V // v ∈ (e : Sym2 V)}) → Sym2 (V ⊕ G.edgeSet) :=
    fun p ↦ s(Sum.inl p.2.1, Sum.inr p.1)
  have hf_inj : Function.Injective f := by
    rintro ⟨e₁, v₁, hv₁⟩ ⟨e₂, v₂, hv₂⟩ h
    rcases Sym2.eq_iff.mp h with ⟨hv, he⟩ | ⟨hbad, _⟩
    · cases hv; cases he; rfl
    · cases hbad
  have hrange : {m | ∃ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) ∧ m = s(Sum.inl v, Sum.inr e)} =
      Set.range f := by
    ext m
    constructor
    · rintro ⟨e, v, hv, rfl⟩
      exact ⟨⟨e, v, hv⟩, rfl⟩
    · rintro ⟨⟨e, v, hv⟩, rfl⟩
      exact ⟨e, v, hv, rfl⟩
  have hdisj : Disjoint (Set.range f) (Sym2.map Sum.inr '' G.lineGraph.edgeSet) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨e, v, _⟩, rfl⟩ ⟨d, _, hd⟩
    induction d with | h e₁ e₂ =>
    rcases Sym2.eq_iff.mp hd with ⟨hbad, _⟩ | ⟨_, hbad⟩ <;> cases hbad
  rw [edgeSet_middleGraph G, hrange, Set.ncard_union_eq hdisj,
    Set.ncard_range_of_injective hf_inj,
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inr_injective)]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have htwo : ∀ e : G.edgeSet, Fintype.card {v : V // v ∈ (e : Sym2 V)} = 2 := by
    rintro ⟨e_val, he⟩
    induction e_val with | h u w =>
    have huw : u ≠ w := G.ne_of_adj he
    have hset : ({v : V | v ∈ s(u, w)}).ncard = 2 := by
      have heq : {v : V | v ∈ s(u, w)} = {u, w} := by ext v; simp
      rw [heq, Set.ncard_pair huw]
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_coe_set_eq {v : V | v ∈ s(u, w)}).trans hset
  simp only [htwo, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ 2,
    Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- `Finset.card` size formula for `(middleGraph G).edgeFinset`:
`#(middleGraph G).edgeFinset = 2 * #G.edgeFinset + #G.lineGraph.edgeFinset`. -/
theorem card_edgeFinset_middleGraph [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    [Fintype (middleGraph G).edgeSet] [Fintype G.lineGraph.edgeSet] :
    (middleGraph G).edgeFinset.card = 2 * G.edgeFinset.card + G.lineGraph.edgeFinset.card := by
  have h1 : (middleGraph G).edgeSet.ncard = (middleGraph G).edgeFinset.card := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, edgeFinset_card]
  have h2 : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, edgeFinset_card]
  have h3 : G.lineGraph.edgeSet.ncard = G.lineGraph.edgeFinset.card := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, edgeFinset_card]
  linarith [ncard_edgeSet_middleGraph G]

end Basic

/-! ### 5. Structural Helpers for Exact Double Domination on Middle Graphs -/

section Helpers

variable {V : Type*}

private lemma edgeSet_val_eq_of_mem_of_mem {G : SimpleGraph V} {e : G.edgeSet} {u v : V}
    (huv : u ≠ v) (hu : u ∈ (e : Sym2 V)) (hv : v ∈ (e : Sym2 V)) :
    (e : Sym2 V) = s(u, v) := by
  rcases e with ⟨e_val, _⟩
  induction e_val with | h a b =>
  rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact absurd rfl huv
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl huv

private lemma closedNeighborSet_middleGraph_inl_subset_inr (G : SimpleGraph V) {v : V}
    {e : G.edgeSet} (hv : v ∈ (e : Sym2 V)) :
    (middleGraph G).closedNeighborSet (Sum.inl v) ⊆
      (middleGraph G).closedNeighborSet (Sum.inr e) := by
  intro y hy
  rw [mem_closedNeighborSet] at hy ⊢
  rcases hy with rfl | hadj
  · exact Or.inr hv
  · cases y with
    | inl u => cases hadj
    | inr e' =>
      by_cases hee : e' = e
      · exact Or.inl (congrArg Sum.inr hee)
      · exact Or.inr (lineGraph_adj_iff_exists.mpr ⟨Ne.symm hee, v, hv, hadj⟩)

end Helpers

/-! ### 6. Non-Existence of Exact Doubly Dominating Sets in $M(G)$ -/

section MiddleGraphNonexistence

variable {V : Type*}

/-- For every finite nonempty graph `G`, no subset `D` is an exact doubly dominating set of the
middle graph `middleGraph G`. -/
theorem not_isExactDoubleDominatingSet_middleGraph [Finite V] [Nonempty V] (G : SimpleGraph V)
    (D : Set (V ⊕ G.edgeSet)) : ¬ IsExactDoubleDominatingSet (middleGraph G) D := by
  intro hD
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hcard₀ := hD.ncard_closedNeighborSet_inter (Sum.inl v₀)
  obtain ⟨x₁, x₂, hx_ne, hv₀_set⟩ := Set.ncard_eq_two.mp hcard₀
  have hex_inr : ∃ e : G.edgeSet, v₀ ∈ (e : Sym2 V) ∧ Sum.inr e ∈ D := by
    have hx_pick : ∃ x ∈ (middleGraph G).closedNeighborSet (Sum.inl v₀) ∩ D, x ≠ Sum.inl v₀ := by
      by_cases h1 : x₁ = Sum.inl v₀
      · refine ⟨x₂, hv₀_set ▸ Set.mem_insert_of_mem x₁ rfl, ?_⟩
        rwa [← h1, ne_comm]
      · exact ⟨x₁, hv₀_set ▸ Set.mem_insert x₁ _, h1⟩
    obtain ⟨x, ⟨hxN, hxD⟩, hxne⟩ := hx_pick
    rw [mem_closedNeighborSet] at hxN
    have hadj : (middleGraph G).Adj (Sum.inl v₀) x := hxN.resolve_left hxne
    cases x with
    | inl u => cases hadj
    | inr e => exact ⟨e, hadj, hxD⟩
  obtain ⟨e, hv₀_e, _⟩ := hex_inr
  have hex_v₁ : ∃ v₁ : V, v₀ ≠ v₁ ∧ (e : Sym2 V) = s(v₀, v₁) := by
    rcases e with ⟨e_val, he_mem⟩
    induction e_val with | h a b =>
    have hab : a ≠ b := G.ne_of_adj he_mem
    rcases Sym2.mem_iff.mp hv₀_e with rfl | rfl
    · exact ⟨b, hab, rfl⟩
    · exact ⟨a, hab.symm, Sym2.eq_swap⟩
  obtain ⟨v₁, hv₀₁, he_eq⟩ := hex_v₁
  have hv₁_e : v₁ ∈ (e : Sym2 V) := by rw [he_eq]; exact Sym2.mem_mk_right v₀ v₁
  have hsub₀ : (middleGraph G).closedNeighborSet (Sum.inl v₀) ∩ D ⊆
      (middleGraph G).closedNeighborSet (Sum.inr e) ∩ D :=
    Set.inter_subset_inter_left D (closedNeighborSet_middleGraph_inl_subset_inr G hv₀_e)
  have hsub₁ : (middleGraph G).closedNeighborSet (Sum.inl v₁) ∩ D ⊆
      (middleGraph G).closedNeighborSet (Sum.inr e) ∩ D :=
    Set.inter_subset_inter_left D (closedNeighborSet_middleGraph_inl_subset_inr G hv₁_e)
  have heq₀ : (middleGraph G).closedNeighborSet (Sum.inl v₀) ∩ D =
      (middleGraph G).closedNeighborSet (Sum.inr e) ∩ D :=
    Set.eq_of_subset_of_ncard_le hsub₀
      (by rw [hD.ncard_closedNeighborSet_inter, hD.ncard_closedNeighborSet_inter])
  have heq₁ : (middleGraph G).closedNeighborSet (Sum.inl v₁) ∩ D =
      (middleGraph G).closedNeighborSet (Sum.inr e) ∩ D :=
    Set.eq_of_subset_of_ncard_le hsub₁
      (by rw [hD.ncard_closedNeighborSet_inter, hD.ncard_closedNeighborSet_inter])
  have hsingle : (middleGraph G).closedNeighborSet (Sum.inl v₀) ∩ D ⊆ {Sum.inr e} := by
    intro y hy
    have hy₁ : y ∈ (middleGraph G).closedNeighborSet (Sum.inl v₁) ∩ D := heq₁.symm ▸ heq₀ ▸ hy
    have hN₀ := (mem_closedNeighborSet _ _ _).mp hy.1
    have hN₁ := (mem_closedNeighborSet _ _ _).mp hy₁.1
    cases y with
    | inl w =>
      have hw₀ : w = v₀ := Sum.inl.inj (hN₀.resolve_right (by simp))
      have hw₁ : w = v₁ := Sum.inl.inj (hN₁.resolve_right (by simp))
      exact absurd (hw₀.symm.trans hw₁) hv₀₁
    | inr e' =>
      have hv₀' : v₀ ∈ (e' : Sym2 V) := hN₀.resolve_left (by simp)
      have hv₁' : v₁ ∈ (e' : Sym2 V) := hN₁.resolve_left (by simp)
      have he' : e' = e := Subtype.ext ((edgeSet_val_eq_of_mem_of_mem hv₀₁ hv₀' hv₁').trans
        he_eq.symm)
      exact Set.mem_singleton_iff.mpr (congrArg Sum.inr he')
  have hle : ((middleGraph G).closedNeighborSet (Sum.inl v₀) ∩ D).ncard ≤ 1 :=
    (Set.ncard_le_ncard hsingle).trans_eq (Set.ncard_singleton _)
  omega

/-- The middle graph `middleGraph G` of any finite nonempty graph `G` admits no exact doubly
dominating set. -/
theorem not_exists_isExactDoubleDominatingSet_middleGraph [Finite V] [Nonempty V]
    (G : SimpleGraph V) : ¬ ∃ D, IsExactDoubleDominatingSet (middleGraph G) D :=
  fun ⟨D, hD⟩ ↦ not_isExactDoubleDominatingSet_middleGraph G D hD

end MiddleGraphNonexistence

end Papers.arxiv_2408_05783
