module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "A note on
   semi-transitivity of Mycielski graphs", arXiv:2408.05066, https://arxiv.org/abs/2408.05066.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05066.Comparability
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Mycielski Graphs, Extended Mycielski Graphs, and Odd Cycles

Develops the Mycielski construction `mycielski` and Hameed's extended Mycielski construction
`extMycielski` on `V ⊕ V ⊕ Unit` for arbitrary (possibly empty or infinite) vertex types:

1. **Constructions and adjacency API (`mycielski`, `extMycielski`)**: spanning subgraph inclusion
   `mycielski G ≤ extMycielski G`, complete-graph coincidence `mycielski G = extMycielski G ↔
   G = ⊤`, and scoped decidable adjacency instances.
2. **Functoriality and hereditary preservation**: canonical induced inclusions `G ↪g mycielski G`
   and `G ↪g extMycielski G`, covariant induced embeddings `mycielskiMap` and `extMycielskiMap`,
   isomorphism lifting `isoMycielski` and `isoExtMycielski`, and preservation of triangle-freeness
   `(mycielski G).CliqueFree 3 ↔ G.CliqueFree 3`.
3. **Bipartite Mycielskians (`isBipartite_isSemiTransitive_mycielski`,
   `isBipartite_isSemiTransitive_extMycielski`)**: every bipartite graph `G` yields `3`-colorable
   and hence semi-transitive `mycielski G` and `extMycielski G`, explicitly oriented via
   `coloringToDigraph` with apex `.inr (.inr ())` as a source, `.inl z → .inr (.inl y)` on all
   cross edges, and directed paths of length at most `2`.
4. **Induced odd-cycle extraction (`exists_cycleGraph_odd_embedding_of_not_isBipartite`)**: every
   non-bipartite simple graph on an arbitrary vertex type contains an induced odd cycle
   `SimpleGraph.cycleGraph (2 * k + 1) ↪g G` for some `k ≥ 1`, lifting functorially into
   `mycielski G` and `extMycielski G`.

## Main declarations

- `mycielski`, `extMycielski`, `mycielski_le_extMycielski`, `mycielski_eq_extMycielski_iff`
- `mycielskiInlEmbedding`, `extMycielskiInlEmbedding`, `mycielskiMap`, `extMycielskiMap`,
  `isoMycielski`, `isoExtMycielski`, `cliqueFree_three_mycielski_iff`
- `bipartiteExtMycielskiColoring`, `isBipartite_colorable_three_extMycielski`,
  `isBipartite_colorable_three_mycielski`, `isBipartite_exists_isSemiTransitive_extMycielski`,
  `isBipartite_exists_concrete_isSemiTransitive_extMycielski`,
  `isBipartite_exists_concrete_isSemiTransitive_mycielski`,
  `isBipartite_isSemiTransitive_extMycielski`, `isBipartite_isSemiTransitive_mycielski`
- `exists_cycleGraph_odd_embedding_of_not_isBipartite`,
  `exists_mycielski_cycleGraph_odd_embedding_of_not_isBipartite`,
  `exists_extMycielski_cycleGraph_odd_embedding_of_not_isBipartite`

## Source correspondence

- `main.tex` (`arXiv:2408.05066`):
  - Section 1.1, line 70 (Mycielski graph `μ(G)`): `mycielski`, `mycielski_def`,
    `mycielski_adj_*`.
  - Section 1.1, line 166 (extended Mycielski graph `μ'(G)` and coincidence `μ'(K_n) = μ(K_n)`):
    `extMycielski`, `extMycielski_def`, `extMycielski_adj_*`, `mycielski_le_extMycielski`,
    `extMycielski_top`, `mycielski_eq_extMycielski_iff`.
  - Section 1.1 and Section 2, line 233 (induced subgraphs and minimal induced odd cycle in
    non-bipartite graphs): `mycielskiInlEmbedding`, `extMycielskiInlEmbedding`, `mycielskiMap`,
    `extMycielskiMap`, `mycielskiInduceEmbedding`, `extMycielskiInduceEmbedding`, `isoMycielski`,
    `isoExtMycielski`, `cliqueFree_three_mycielski_iff`,
    `exists_cycleGraph_odd_embedding_of_not_isBipartite`,
    `exists_mycielski_cycleGraph_odd_embedding_of_not_isBipartite`,
    `exists_extMycielski_cycleGraph_odd_embedding_of_not_isBipartite`.
  - Section 2, line 235 (bipartite Mycielskians admit semi-transitive orientations with apex as
    source, `.inl z → .inr (.inl y)` on cross edges, and max directed path length `≤ 2`):
    `bipartiteExtMycielskiColoring`, `isBipartite_colorable_three_extMycielski`,
    `isBipartite_colorable_three_mycielski`, `isBipartite_exists_isSemiTransitive_extMycielski`,
    `isBipartite_exists_concrete_isSemiTransitive_extMycielski`,
    `isBipartite_exists_concrete_isSemiTransitive_mycielski`,
    `isBipartite_isSemiTransitive_extMycielski`, `isBipartite_isSemiTransitive_mycielski`.
-/

public section

namespace Papers.arxiv_2408_05066

open Function

section MycielskianDefs

variable {V : Type*}

/-- The Mycielski graph `μ(G)` on `V ⊕ V ⊕ Unit`: `Sum.inl v` copies `G`, `Sum.inr (.inl v)`
mirrors the open neighborhood of `v` inside `Sum.inl '' Set.univ`, and `Sum.inr (.inr ())` is an
apex adjacent precisely to all shadow vertices `Sum.inr (.inl v)`. -/
def mycielski (G : SimpleGraph V) : SimpleGraph (V ⊕ V ⊕ Unit) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr (.inl v) => G.Adj u v
    | .inr (.inl u), .inl v => G.Adj u v
    | .inr (.inl _), .inr (.inr _) => True
    | .inr (.inr _), .inr (.inl _) => True
    | _, _ => False
  symm := ⟨by rintro (_ | _ | _) (_ | _ | _) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (u | u | _) h <;> first | exact G.loopless.irrefl u h | exact h⟩

/-- Definitional unfolding of `mycielski`. -/
lemma mycielski_def (G : SimpleGraph V) :
    mycielski G =
      { Adj := fun x y ↦ match x, y with
          | .inl u, .inl v => G.Adj u v
          | .inl u, .inr (.inl v) => G.Adj u v
          | .inr (.inl u), .inl v => G.Adj u v
          | .inr (.inl _), .inr (.inr _) => True
          | .inr (.inr _), .inr (.inl _) => True
          | _, _ => False
        symm := ⟨by rintro (_ | _ | _) (_ | _ | _) h <;> first | exact h | exact h.symm⟩
        loopless :=
          ⟨by rintro (u | u | _) h <;> first | exact G.loopless.irrefl u h | exact h⟩ } := by
  rfl

/-- Decidable adjacency for `mycielski G` from decidable adjacency for `G`. -/
scoped instance instDecidableRelMycielskiAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (mycielski G).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v))
  | .inl u, .inr (.inl v) => inferInstanceAs (Decidable (G.Adj u v))
  | .inl _, .inr (.inr _) => inferInstanceAs (Decidable False)
  | .inr (.inl u), .inl v => inferInstanceAs (Decidable (G.Adj u v))
  | .inr (.inl _), .inr (.inl _) => inferInstanceAs (Decidable False)
  | .inr (.inl _), .inr (.inr _) => inferInstanceAs (Decidable True)
  | .inr (.inr _), .inl _ => inferInstanceAs (Decidable False)
  | .inr (.inr _), .inr (.inl _) => inferInstanceAs (Decidable True)
  | .inr (.inr _), .inr (.inr _) => inferInstanceAs (Decidable False)

/-- Adjacency between two original vertices in `mycielski G` is adjacency in `G`. -/
@[simp, grind =] theorem mycielski_adj_inl_inl (G : SimpleGraph V) (u v : V) :
    (mycielski G).Adj (.inl u) (.inl v) ↔ G.Adj u v := by rfl

/-- Adjacency from an original vertex to a shadow vertex in `mycielski G`. -/
@[simp, grind =] theorem mycielski_adj_inl_inr_inl (G : SimpleGraph V) (u v : V) :
    (mycielski G).Adj (.inl u) (.inr (.inl v)) ↔ G.Adj u v := by rfl

/-- Original vertices are never adjacent to the apex in `mycielski G`. -/
@[simp] theorem mycielski_adj_inl_inr_inr (G : SimpleGraph V) (u : V) :
    ¬ (mycielski G).Adj (.inl u) (.inr (.inr ())) := by exact id

/-- Adjacency from a shadow vertex to an original vertex in `mycielski G`. -/
@[simp, grind =] theorem mycielski_adj_inr_inl_inl (G : SimpleGraph V) (u v : V) :
    (mycielski G).Adj (.inr (.inl u)) (.inl v) ↔ G.Adj u v := by rfl

/-- Shadow vertices are pairwise non-adjacent in `mycielski G`. -/
@[simp] theorem mycielski_adj_inr_inl_inr_inl (G : SimpleGraph V) (u v : V) :
    ¬ (mycielski G).Adj (.inr (.inl u)) (.inr (.inl v)) := by exact id

/-- Every shadow vertex is adjacent to the apex in `mycielski G`. -/
@[simp] theorem mycielski_adj_inr_inl_inr_inr (G : SimpleGraph V) (u : V) :
    (mycielski G).Adj (.inr (.inl u)) (.inr (.inr ())) := by trivial

/-- The apex is never adjacent to original vertices in `mycielski G`. -/
@[simp] theorem mycielski_adj_inr_inr_inl (G : SimpleGraph V) (v : V) :
    ¬ (mycielski G).Adj (.inr (.inr ())) (.inl v) := by exact id

/-- The apex is adjacent to every shadow vertex in `mycielski G`. -/
@[simp] theorem mycielski_adj_inr_inr_inr_inl (G : SimpleGraph V) (v : V) :
    (mycielski G).Adj (.inr (.inr ())) (.inr (.inl v)) := by trivial

/-- The apex is non-adjacent to itself in `mycielski G`. -/
theorem mycielski_adj_inr_inr_inr_inr (G : SimpleGraph V) :
    ¬ (mycielski G).Adj (.inr (.inr ())) (.inr (.inr ())) := by exact id

/-- Hameed's extended Mycielski graph `μ'(G)` on `V ⊕ V ⊕ Unit`, obtained from `mycielski G` by
joining every shadow vertex `Sum.inr (.inl v)` to every original vertex `Sum.inl u` with
`u ≠ v`. -/
def extMycielski (G : SimpleGraph V) : SimpleGraph (V ⊕ V ⊕ Unit) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr (.inl v) => u ≠ v
    | .inr (.inl u), .inl v => u ≠ v
    | .inr (.inl _), .inr (.inr _) => True
    | .inr (.inr _), .inr (.inl _) => True
    | _, _ => False
  symm := ⟨by rintro (_ | _ | _) (_ | _ | _) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (u | u | _) h <;> first | exact G.loopless.irrefl u h | exact h⟩

/-- Definitional unfolding of `extMycielski`. -/
lemma extMycielski_def (G : SimpleGraph V) :
    extMycielski G =
      { Adj := fun x y ↦ match x, y with
          | .inl u, .inl v => G.Adj u v
          | .inl u, .inr (.inl v) => u ≠ v
          | .inr (.inl u), .inl v => u ≠ v
          | .inr (.inl _), .inr (.inr _) => True
          | .inr (.inr _), .inr (.inl _) => True
          | _, _ => False
        symm := ⟨by rintro (_ | _ | _) (_ | _ | _) h <;> first | exact h | exact h.symm⟩
        loopless :=
          ⟨by rintro (u | u | _) h <;> first | exact G.loopless.irrefl u h | exact h⟩ } := by
  rfl

/-- Decidable adjacency for `extMycielski G` from `[DecidableEq V]` and `[DecidableRel G.Adj]`. -/
scoped instance instDecidableRelExtMycielskiAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (extMycielski G).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v))
  | .inl u, .inr (.inl v) => inferInstanceAs (Decidable (u ≠ v))
  | .inl _, .inr (.inr _) => inferInstanceAs (Decidable False)
  | .inr (.inl u), .inl v => inferInstanceAs (Decidable (u ≠ v))
  | .inr (.inl _), .inr (.inl _) => inferInstanceAs (Decidable False)
  | .inr (.inl _), .inr (.inr _) => inferInstanceAs (Decidable True)
  | .inr (.inr _), .inl _ => inferInstanceAs (Decidable False)
  | .inr (.inr _), .inr (.inl _) => inferInstanceAs (Decidable True)
  | .inr (.inr _), .inr (.inr _) => inferInstanceAs (Decidable False)

/-- Adjacency between two original vertices in `extMycielski G` is adjacency in `G`. -/
@[simp, grind =] theorem extMycielski_adj_inl_inl (G : SimpleGraph V) (u v : V) :
    (extMycielski G).Adj (.inl u) (.inl v) ↔ G.Adj u v := by rfl

/-- Adjacency from an original vertex to a shadow vertex in `extMycielski G`. -/
@[simp, grind =] theorem extMycielski_adj_inl_inr_inl (G : SimpleGraph V) (u v : V) :
    (extMycielski G).Adj (.inl u) (.inr (.inl v)) ↔ u ≠ v := by rfl

/-- Original vertices are never adjacent to the apex in `extMycielski G`. -/
@[simp] theorem extMycielski_adj_inl_inr_inr (G : SimpleGraph V) (u : V) :
    ¬ (extMycielski G).Adj (.inl u) (.inr (.inr ())) := by exact id

/-- Adjacency from a shadow vertex to an original vertex in `extMycielski G`. -/
@[simp, grind =] theorem extMycielski_adj_inr_inl_inl (G : SimpleGraph V) (u v : V) :
    (extMycielski G).Adj (.inr (.inl u)) (.inl v) ↔ u ≠ v := by rfl

/-- Shadow vertices are pairwise non-adjacent in `extMycielski G`. -/
@[simp] theorem extMycielski_adj_inr_inl_inr_inl (G : SimpleGraph V) (u v : V) :
    ¬ (extMycielski G).Adj (.inr (.inl u)) (.inr (.inl v)) := by exact id

/-- Every shadow vertex is adjacent to the apex in `extMycielski G`. -/
@[simp] theorem extMycielski_adj_inr_inl_inr_inr (G : SimpleGraph V) (u : V) :
    (extMycielski G).Adj (.inr (.inl u)) (.inr (.inr ())) := by trivial

/-- The apex is never adjacent to original vertices in `extMycielski G`. -/
@[simp] theorem extMycielski_adj_inr_inr_inl (G : SimpleGraph V) (v : V) :
    ¬ (extMycielski G).Adj (.inr (.inr ())) (.inl v) := by exact id

/-- The apex is adjacent to every shadow vertex in `extMycielski G`. -/
@[simp] theorem extMycielski_adj_inr_inr_inr_inl (G : SimpleGraph V) (v : V) :
    (extMycielski G).Adj (.inr (.inr ())) (.inr (.inl v)) := by trivial

/-- The apex is non-adjacent to itself in `extMycielski G`. -/
theorem extMycielski_adj_inr_inr_inr_inr (G : SimpleGraph V) :
    ¬ (extMycielski G).Adj (.inr (.inr ())) (.inr (.inr ())) := by exact id

end MycielskianDefs

section MycielskianProperties

variable {V W X : Type*}

/-- `mycielski G` is a spanning subgraph of `extMycielski G`. -/
theorem mycielski_le_extMycielski (G : SimpleGraph V) : mycielski G ≤ extMycielski G := by
  rintro (u | u | _) (v | v | _) h
  · exact h
  · exact ((mycielski_adj_inl_inr_inl G u v).mp h).ne
  · exact h.elim
  · exact ((mycielski_adj_inr_inl_inl G u v).mp h).ne
  · exact h.elim
  · trivial
  · exact h.elim
  · trivial
  · exact h.elim

/-- On a complete graph `⊤`, `extMycielski` and `mycielski` coincide. -/
theorem extMycielski_top :
    extMycielski (⊤ : SimpleGraph V) = mycielski (⊤ : SimpleGraph V) := by
  ext (u | u | ux) (v | v | vy)
  all_goals try cases ux
  all_goals try cases vy
  all_goals simp

/-- `mycielski G = extMycielski G` if and only if `G = ⊤`. -/
theorem mycielski_eq_extMycielski_iff (G : SimpleGraph V) :
    mycielski G = extMycielski G ↔ G = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ extMycielski_top.symm⟩
  ext u v
  refine ⟨fun hadj ↦ hadj.ne, fun hne ↦ ?_⟩
  have h1 : (extMycielski G).Adj (.inl u) (.inr (.inl v)) := hne
  rwa [← h] at h1

/-- Canonical induced graph embedding `G ↪g mycielski G` onto the original vertices. -/
def mycielskiInlEmbedding (G : SimpleGraph V) : G ↪g mycielski G where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := .rfl

/-- Evaluation of `mycielskiInlEmbedding G`. -/
@[simp] theorem mycielskiInlEmbedding_apply (G : SimpleGraph V) (v : V) :
    mycielskiInlEmbedding G v = .inl v := by rfl

/-- Canonical induced graph embedding `G ↪g extMycielski G` onto the original vertices. -/
def extMycielskiInlEmbedding (G : SimpleGraph V) : G ↪g extMycielski G where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := .rfl

/-- Evaluation of `extMycielskiInlEmbedding G`. -/
@[simp] theorem extMycielskiInlEmbedding_apply (G : SimpleGraph V) (v : V) :
    extMycielskiInlEmbedding G v = .inl v := by rfl

/-- Induced-embedding functoriality for `mycielski`. -/
def mycielskiMap {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    mycielski G ↪g mycielski H where
  toFun := Sum.map f (Sum.map f id)
  inj' := f.injective.sumMap (f.injective.sumMap injective_id)
  map_rel_iff' := by
    rintro (u | u | ux) (v | v | vy)
    all_goals try cases ux
    all_goals try cases vy
    all_goals simp [f.map_adj_iff]

/-- Evaluation of `mycielskiMap f` on an original vertex `.inl v`. -/
@[simp] theorem mycielskiMap_inl {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (v : V) :
    mycielskiMap f (.inl v) = .inl (f v) := by rfl

/-- Evaluation of `mycielskiMap f` on a shadow vertex `.inr (.inl v)`. -/
@[simp] theorem mycielskiMap_inr_inl {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (v : V) : mycielskiMap f (.inr (.inl v)) = .inr (.inl (f v)) := by rfl

/-- Evaluation of `mycielskiMap f` on the apex `.inr (.inr ())`. -/
@[simp] theorem mycielskiMap_inr_inr {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    mycielskiMap f (.inr (.inr ())) = .inr (.inr ()) := by rfl

/-- Functorial identity law for `mycielskiMap`. -/
@[simp] theorem mycielskiMap_id (G : SimpleGraph V) :
    mycielskiMap (SimpleGraph.Embedding.refl (G := G)) = SimpleGraph.Embedding.refl := by
  ext (v | v | _) <;> rfl

/-- Functorial composition law for `mycielskiMap`. -/
@[simp] theorem mycielskiMap_comp {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X}
    (g : H ↪g K) (f : G ↪g H) :
    mycielskiMap (g.comp f) = (mycielskiMap g).comp (mycielskiMap f) := by
  ext (v | v | _) <;> rfl

/-- Induced-embedding functoriality for `extMycielski`. -/
def extMycielskiMap {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    extMycielski G ↪g extMycielski H where
  toFun := Sum.map f (Sum.map f id)
  inj' := f.injective.sumMap (f.injective.sumMap injective_id)
  map_rel_iff' := by
    rintro (u | u | ux) (v | v | vy)
    all_goals try cases ux
    all_goals try cases vy
    all_goals simp [f.map_adj_iff, f.injective.eq_iff]

/-- Evaluation of `extMycielskiMap f` on an original vertex `.inl v`. -/
@[simp] theorem extMycielskiMap_inl {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (v : V) : extMycielskiMap f (.inl v) = .inl (f v) := by rfl

/-- Evaluation of `extMycielskiMap f` on a shadow vertex `.inr (.inl v)`. -/
@[simp] theorem extMycielskiMap_inr_inl {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (v : V) :
    extMycielskiMap f (.inr (.inl v)) = .inr (.inl (f v)) := by rfl

/-- Evaluation of `extMycielskiMap f` on the apex `.inr (.inr ())`. -/
@[simp] theorem extMycielskiMap_inr_inr {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    extMycielskiMap f (.inr (.inr ())) = .inr (.inr ()) := by rfl

/-- Functorial identity law for `extMycielskiMap`. -/
@[simp] theorem extMycielskiMap_id (G : SimpleGraph V) :
    extMycielskiMap (SimpleGraph.Embedding.refl (G := G)) = SimpleGraph.Embedding.refl := by
  ext (v | v | _) <;> rfl

/-- Functorial composition law for `extMycielskiMap`. -/
@[simp] theorem extMycielskiMap_comp {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X}
    (g : H ↪g K) (f : G ↪g H) :
    extMycielskiMap (g.comp f) = (extMycielskiMap g).comp (extMycielskiMap f) := by
  ext (v | v | _) <;> rfl

/-- The Mycielskian of an induced subgraph embeds as an induced subgraph of `mycielski G`. -/
def mycielskiInduceEmbedding (G : SimpleGraph V) (S : Set V) :
    mycielski (G.induce S) ↪g mycielski G :=
  mycielskiMap (SimpleGraph.Embedding.induce S)

/-- Definitional unfolding of `mycielskiInduceEmbedding`. -/
lemma mycielskiInduceEmbedding_def (G : SimpleGraph V) (S : Set V) :
    mycielskiInduceEmbedding G S = mycielskiMap (SimpleGraph.Embedding.induce S) := by rfl

/-- Evaluation of `mycielskiInduceEmbedding`. -/
@[simp] theorem mycielskiInduceEmbedding_apply (G : SimpleGraph V) (S : Set V)
    (x : S ⊕ S ⊕ Unit) :
    mycielskiInduceEmbedding G S x =
      mycielskiMap (SimpleGraph.Embedding.induce (G := G) S) x := by rfl

/-- The extended Mycielskian of an induced subgraph embeds as an induced subgraph of
`extMycielski G`. -/
def extMycielskiInduceEmbedding (G : SimpleGraph V) (S : Set V) :
    extMycielski (G.induce S) ↪g extMycielski G :=
  extMycielskiMap (SimpleGraph.Embedding.induce S)

/-- Definitional unfolding of `extMycielskiInduceEmbedding`. -/
lemma extMycielskiInduceEmbedding_def (G : SimpleGraph V) (S : Set V) :
    extMycielskiInduceEmbedding G S = extMycielskiMap (SimpleGraph.Embedding.induce S) := by rfl

/-- Evaluation of `extMycielskiInduceEmbedding`. -/
@[simp] theorem extMycielskiInduceEmbedding_apply (G : SimpleGraph V) (S : Set V)
    (x : S ⊕ S ⊕ Unit) :
    extMycielskiInduceEmbedding G S x =
      extMycielskiMap (SimpleGraph.Embedding.induce (G := G) S) x := by rfl

/-- Graph isomorphisms lift functorially to `mycielski`. -/
def isoMycielski {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    mycielski G ≃g mycielski H where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.sumCongr e.toEquiv (Equiv.refl Unit))
  map_rel_iff' := by
    rintro (u | u | ux) (v | v | vy)
    all_goals try cases ux
    all_goals try cases vy
    all_goals simp [e.map_adj_iff]

/-- Evaluation of `isoMycielski e` on an original vertex `.inl v`. -/
@[simp] theorem isoMycielski_inl {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    isoMycielski e (.inl v) = .inl (e v) := by rfl

/-- Evaluation of `isoMycielski e` on a shadow vertex `.inr (.inl v)`. -/
@[simp] theorem isoMycielski_inr_inl {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    isoMycielski e (.inr (.inl v)) = .inr (.inl (e v)) := by rfl

/-- Evaluation of `isoMycielski e` on the apex `.inr (.inr ())`. -/
@[simp] theorem isoMycielski_inr_inr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    isoMycielski e (.inr (.inr ())) = .inr (.inr ()) := by rfl

/-- Graph isomorphisms lift functorially to `extMycielski`. -/
def isoExtMycielski {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    extMycielski G ≃g extMycielski H where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.sumCongr e.toEquiv (Equiv.refl Unit))
  map_rel_iff' := by
    rintro (u | u | ux) (v | v | vy)
    all_goals try cases ux
    all_goals try cases vy
    all_goals simp [e.map_adj_iff, e.injective.eq_iff]

/-- Evaluation of `isoExtMycielski e` on an original vertex `.inl v`. -/
@[simp] theorem isoExtMycielski_inl {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) :
    isoExtMycielski e (.inl v) = .inl (e v) := by rfl

/-- Evaluation of `isoExtMycielski e` on a shadow vertex `.inr (.inl v)`. -/
@[simp] theorem isoExtMycielski_inr_inl {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    isoExtMycielski e (.inr (.inl v)) = .inr (.inl (e v)) := by rfl

/-- Evaluation of `isoExtMycielski e` on the apex `.inr (.inr ())`. -/
@[simp] theorem isoExtMycielski_inr_inr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    isoExtMycielski e (.inr (.inr ())) = .inr (.inr ()) := by rfl

private lemma not_triangle_of_cliqueFree_three {α : Type*} {G : SimpleGraph α}
    (h : G.CliqueFree 3) {a b c : α} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    False := by
  classical
  refine h {a, b, c} ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hab
    · exact hca.symm
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hca
    · exact hbc.symm
    · exact (hxy rfl).elim
  · rw [Finset.card_insert_of_notMem (by simp [hab.ne, hca.symm.ne]), Finset.card_pair hbc.ne]

/-- The Mycielski construction preserves triangle-freeness: `(mycielski G).CliqueFree 3` if and
only if `G.CliqueFree 3`. -/
theorem cliqueFree_three_mycielski_iff (G : SimpleGraph V) :
    (mycielski G).CliqueFree 3 ↔ G.CliqueFree 3 := by
  classical
  constructor
  · intro h s hs
    obtain ⟨a, b, c, hab, hac, hbc, hs_eq⟩ := Finset.card_eq_three.mp hs.2
    have ha : a ∈ s := hs_eq ▸ by simp
    have hb : b ∈ s := hs_eq ▸ by simp
    have hc : c ∈ s := hs_eq ▸ by simp
    have h1 := hs.1 ha hb hab
    have h2 := hs.1 hb hc hbc
    have h3 := hs.1 hc ha hac.symm
    exact not_triangle_of_cliqueFree_three h
      ((mycielski_adj_inl_inl G a b).mpr h1)
      ((mycielski_adj_inl_inl G b c).mpr h2)
      ((mycielski_adj_inl_inl G c a).mpr h3)
  · intro h s hs
    obtain ⟨a, b, c, hab, hac, hbc, hs_eq⟩ := Finset.card_eq_three.mp hs.2
    have ha : a ∈ s := hs_eq ▸ by simp
    have hb : b ∈ s := hs_eq ▸ by simp
    have hc : c ∈ s := hs_eq ▸ by simp
    have h1 := hs.1 ha hb hab
    have h2 := hs.1 hb hc hbc
    have h3 := hs.1 hc ha hac.symm
    rcases a with a | a | ax <;> rcases b with b | b | bx <;> rcases c with c | c | cx
    all_goals try cases ax
    all_goals try cases bx
    all_goals try cases cx
    all_goals simp only [mycielski_adj_inl_inl, mycielski_adj_inl_inr_inl,
      mycielski_adj_inr_inl_inl, mycielski_adj_inr_inl_inr_inl, mycielski_adj_inr_inl_inr_inr,
      mycielski_adj_inr_inr_inr_inl, mycielski_adj_inl_inr_inr, mycielski_adj_inr_inr_inl,
      mycielski_adj_inr_inr_inr_inr] at h1 h2 h3
    all_goals exact not_triangle_of_cliqueFree_three h h1 h2 h3

end MycielskianProperties

section BipartiteMycielskian

variable {V : Type*}

/-- Proper `3`-coloring of `extMycielski G` induced by a `2`-coloring `c` of `G`: original
vertices keep their color in `{0, 1}`, shadow vertices receive color `2`, and the apex receives
color `0`. -/
def bipartiteExtMycielskiColoring {G : SimpleGraph V} (c : G.Coloring (Fin 2)) :
    (extMycielski G).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk
    (fun
      | .inl v => ⟨(c v).val, (c v).isLt.trans (by decide)⟩
      | .inr (.inl _) => 2
      | .inr (.inr _) => 0)
    (fun {x y} hxy ↦ by
      rcases x with u | u | ux <;> rcases y with v | v | vy
      all_goals try cases ux
      all_goals try cases vy
      all_goals simp only [extMycielski_adj_inl_inl, extMycielski_adj_inl_inr_inl,
        extMycielski_adj_inr_inl_inl, extMycielski_adj_inr_inl_inr_inl,
        extMycielski_adj_inr_inl_inr_inr, extMycielski_adj_inr_inr_inr_inl,
        extMycielski_adj_inl_inr_inr, extMycielski_adj_inr_inr_inl,
        extMycielski_adj_inr_inr_inr_inr] at hxy
      · intro heq
        exact c.valid hxy (Fin.ext (by simpa using congrArg Fin.val heq))
      · have := (c u).isLt
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only at hv
        omega
      · have := (c v).isLt
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only at hv
        omega
      · dsimp only; decide
      · dsimp only; decide)

/-- Definitional unfolding of `bipartiteExtMycielskiColoring`. -/
lemma bipartiteExtMycielskiColoring_def {G : SimpleGraph V} (c : G.Coloring (Fin 2)) :
    (bipartiteExtMycielskiColoring c : V ⊕ V ⊕ Unit → Fin 3) = fun
      | .inl v => ⟨(c v).val, (c v).isLt.trans (by decide)⟩
      | .inr (.inl _) => 2
      | .inr (.inr _) => 0 := by
  rfl

/-- Color assigned by `bipartiteExtMycielskiColoring c` to an original vertex `.inl v`. -/
@[simp] theorem bipartiteExtMycielskiColoring_inl {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    (v : V) :
    bipartiteExtMycielskiColoring c (.inl v) = ⟨(c v).val, (c v).isLt.trans (by decide)⟩ := by
  rfl

/-- Color assigned by `bipartiteExtMycielskiColoring c` to a shadow vertex `.inr (.inl v)`. -/
@[simp] theorem bipartiteExtMycielskiColoring_inr_inl {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) (v : V) :
    bipartiteExtMycielskiColoring c (.inr (.inl v)) = 2 := by rfl

/-- Color assigned by `bipartiteExtMycielskiColoring c` to the apex `.inr (.inr ())`. -/
@[simp] theorem bipartiteExtMycielskiColoring_inr_inr {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) :
    bipartiteExtMycielskiColoring c (.inr (.inr ())) = 0 := by rfl

/-- Every bipartite graph `G` yields a `3`-colorable extended Mycielski graph `extMycielski G`. -/
theorem isBipartite_colorable_three_extMycielski {G : SimpleGraph V} (h : G.IsBipartite) :
    (extMycielski G).Colorable 3 := by
  obtain ⟨c⟩ := h
  exact ⟨bipartiteExtMycielskiColoring c⟩

/-- Every bipartite graph `G` yields a `3`-colorable Mycielski graph `mycielski G`. -/
theorem isBipartite_colorable_three_mycielski {G : SimpleGraph V} (h : G.IsBipartite) :
    (mycielski G).Colorable 3 :=
  (isBipartite_colorable_three_extMycielski h).mono_left (mycielski_le_extMycielski G)

/-- Every bipartite graph `G` yields a semi-transitive extended Mycielski graph `extMycielski G`
admitting an orientation whose directed paths have length at most `2`. -/
theorem isBipartite_exists_isSemiTransitive_extMycielski {G : SimpleGraph V} (h : G.IsBipartite) :
    ∃ D : Digraph (V ⊕ V ⊕ Unit), D.IsOrientationOf (extMycielski G) ∧
      IsSemiTransitiveDigraph D ∧
      ∀ (k : ℕ) (v : Fin (k + 1) → V ⊕ V ⊕ Unit),
        (∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ)) → k ≤ 2 :=
  colorable_exists_isSemiTransitive_of_le_three le_rfl (isBipartite_colorable_three_extMycielski h)

/-- Explicit semi-transitive orientation of `extMycielski G` from a `2`-coloring of `G`:
`D := coloringToDigraph (bipartiteExtMycielskiColoring c)` makes the apex a source, directs every
cross edge from `.inl z` to `.inr (.inl y)`, orients original edges from color `0` to color `1`,
and has maximum directed path length at most `2`. -/
theorem isBipartite_exists_concrete_isSemiTransitive_extMycielski {G : SimpleGraph V}
    (h : G.IsBipartite) :
    ∃ (c : G.Coloring (Fin 2)),
      let D := coloringToDigraph (bipartiteExtMycielskiColoring c)
      D.IsOrientationOf (extMycielski G) ∧ IsSemiTransitiveDigraph D ∧
        D.IsSource (.inr (.inr ())) ∧
        (∀ z y : V, (extMycielski G).Adj (.inl z) (.inr (.inl y)) →
          D.Adj (.inl z) (.inr (.inl y))) ∧
        (∀ u v : V, G.Adj u v → (D.Adj (.inl u) (.inl v) ↔ c u < c v)) ∧
        ∀ (k : ℕ) (v : Fin (k + 1) → V ⊕ V ⊕ Unit),
          (∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ)) → k ≤ 2 := by
  obtain ⟨c⟩ := h
  refine ⟨c, coloringToDigraph_isOrientationOf _,
    coloringToDigraph_isSemiTransitiveDigraph_of_le_three le_rfl _, ?_, ?_, ?_, ?_⟩
  · rw [Digraph.isSource_iff]
    intro u hu
    rw [coloringToDigraph_adj] at hu
    simp only [bipartiteExtMycielskiColoring_inr_inr] at hu
    exact (Fin.not_lt_zero _ hu.2).elim
  · intro z y hzy
    rw [coloringToDigraph_adj]
    refine ⟨hzy, ?_⟩
    simp only [bipartiteExtMycielskiColoring_inl, bipartiteExtMycielskiColoring_inr_inl]
    exact (c z).isLt
  · intro u v huv
    simp only [coloringToDigraph_adj, extMycielski_adj_inl_inl,
      bipartiteExtMycielskiColoring_inl]
    exact ⟨fun ⟨_, hlt⟩ ↦ hlt, fun hlt ↦ ⟨huv, hlt⟩⟩
  · intro k v hstep
    have hlt := coloringToDigraph_path_length_lt (bipartiteExtMycielskiColoring c) hstep
    omega

/-- Explicit semi-transitive orientation of `mycielski G` for bipartite `G`: induced by the
`3`-coloring `bipartiteExtMycielskiColoring c` restricted along `mycielski G ≤ extMycielski G`,
making the apex a source, directing every edge `.inl z`–`.inr (.inl y)` as `.inl z → .inr (.inl y)`,
orienting original edges from color `0` to color `1`, and bounding directed path lengths by `2`. -/
theorem isBipartite_exists_concrete_isSemiTransitive_mycielski {G : SimpleGraph V}
    (h : G.IsBipartite) :
    ∃ (c : G.Coloring (Fin 2)),
      let col : (mycielski G).Coloring (Fin 3) :=
        SimpleGraph.Coloring.mk (bipartiteExtMycielskiColoring c) fun hxy ↦
          (bipartiteExtMycielskiColoring c).valid (mycielski_le_extMycielski G hxy)
      let D := coloringToDigraph col
      D.IsOrientationOf (mycielski G) ∧ IsSemiTransitiveDigraph D ∧
        D.IsSource (.inr (.inr ())) ∧
        (∀ z y : V, (mycielski G).Adj (.inl z) (.inr (.inl y)) →
          D.Adj (.inl z) (.inr (.inl y))) ∧
        (∀ u v : V, G.Adj u v → (D.Adj (.inl u) (.inl v) ↔ c u < c v)) ∧
        ∀ (k : ℕ) (v : Fin (k + 1) → V ⊕ V ⊕ Unit),
          (∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ)) → k ≤ 2 := by
  obtain ⟨c⟩ := h
  let col : (mycielski G).Coloring (Fin 3) :=
    SimpleGraph.Coloring.mk (bipartiteExtMycielskiColoring c) fun hxy ↦
      (bipartiteExtMycielskiColoring c).valid (mycielski_le_extMycielski G hxy)
  refine ⟨c, coloringToDigraph_isOrientationOf col,
    coloringToDigraph_isSemiTransitiveDigraph_of_le_three le_rfl col, ?_, ?_, ?_, ?_⟩
  · rw [Digraph.isSource_iff]
    intro u hu
    rw [coloringToDigraph_adj] at hu
    have hlt : col u < col (.inr (.inr ())) := hu.2
    have h0 : col (.inr (.inr ())) = 0 := bipartiteExtMycielskiColoring_inr_inr c
    rw [h0] at hlt
    exact (Fin.not_lt_zero _ hlt).elim
  · intro z y hzy
    rw [coloringToDigraph_adj]
    refine ⟨hzy, ?_⟩
    change bipartiteExtMycielskiColoring c (.inl z) <
      bipartiteExtMycielskiColoring c (.inr (.inl y))
    simp only [bipartiteExtMycielskiColoring_inl, bipartiteExtMycielskiColoring_inr_inl]
    exact (c z).isLt
  · intro u v huv
    simp only [coloringToDigraph_adj, mycielski_adj_inl_inl]
    change (G.Adj u v ∧ bipartiteExtMycielskiColoring c (.inl u) <
      bipartiteExtMycielskiColoring c (.inl v)) ↔ c u < c v
    simp only [bipartiteExtMycielskiColoring_inl]
    exact ⟨fun ⟨_, hlt⟩ ↦ hlt, fun hlt ↦ ⟨huv, hlt⟩⟩
  · intro k v hstep
    have hlt := coloringToDigraph_path_length_lt col hstep
    omega

/-- For every bipartite simple graph `G`, `extMycielski G` is semi-transitive. -/
theorem isBipartite_isSemiTransitive_extMycielski {G : SimpleGraph V} (h : G.IsBipartite) :
    IsSemiTransitive (extMycielski G) :=
  colorable_isSemiTransitive_three (isBipartite_colorable_three_extMycielski h)

/-- For every bipartite simple graph `G`, `mycielski G` is semi-transitive. -/
theorem isBipartite_isSemiTransitive_mycielski {G : SimpleGraph V} (h : G.IsBipartite) :
    IsSemiTransitive (mycielski G) :=
  colorable_isSemiTransitive_three (isBipartite_colorable_three_mycielski h)

end BipartiteMycielskian

section OddCycleExtraction

variable {V : Type*}

private def cycleGraphEmbeddingOfMinimalOddWalk {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (hodd : Odd p.length)
    (hmin : ∀ ⦃w : V⦄ (q : G.Walk w w), Odd q.length → p.length ≤ q.length) :
    SimpleGraph.cycleGraph p.length ↪g G := by
  have h3 : 3 ≤ p.length := by
    rcases p with _ | ⟨h1, _ | ⟨_, _⟩⟩
    · simp at hodd
    · exact absurd rfl h1.ne
    · obtain ⟨k, hk⟩ := hodd; simp only [SimpleGraph.Walk.length_cons] at hk ⊢; omega
  have subwalk (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
      ∃ s : G.Walk (p.getVert i) (p.getVert j), s.length = j - i :=
    ⟨((p.drop i).take (j - i)).copy rfl
        (by rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le hij]),
      by rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
        SimpleGraph.Walk.drop_length, Nat.min_eq_left (by omega)]⟩
  have complWalk (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
      ∃ r : G.Walk (p.getVert j) (p.getVert i), r.length = p.length - (j - i) :=
    ⟨(p.drop j).append (p.take i), by
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.drop_length,
        SimpleGraph.Walk.take_length, Nat.min_eq_left (hij.trans hj)]
      omega⟩
  have odd_split {a b : V} (w1 : G.Walk a a) (w2 : G.Walk b b)
      (ho : Odd (w1.length + w2.length)) :
      p.length ≤ w1.length ∨ p.length ≤ w2.length :=
    (Nat.even_or_odd w1.length).elim
      (fun he1 ↦ (Nat.even_or_odd w2.length).elim
        (fun he2 ↦ absurd (he1.add he2) (Nat.not_even_iff_odd.mpr ho))
        (fun ho2 ↦ .inr (hmin w2 ho2))) (fun ho1 ↦ .inl (hmin w1 ho1))
  have hinj : Injective (fun i : Fin p.length ↦ p.getVert i.val) := by
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne)
        (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hne)))
    obtain ⟨s, hs⟩ := subwalk i.val j.val hlt.le j.isLt.le
    obtain ⟨r, hr⟩ := complWalk i.val j.val hlt.le j.isLt.le
    let s' := s.copy rfl hij.symm
    let r' := r.copy hij.symm rfl
    have hsum : s'.length + r'.length = p.length := by
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_copy, hs, hr]; omega
    rcases odd_split s' r' (hsum.symm ▸ hodd) with hle | hle <;>
      [rw [SimpleGraph.Walk.length_copy, hs] at hle;
        rw [SimpleGraph.Walk.length_copy, hr] at hle] <;> omega
  have hno_chord (i j : ℕ) (hij : i + 1 < j) (hj : j < p.length)
      (hclose : ¬ (i = 0 ∧ j + 1 = p.length)) (hadj : G.Adj (p.getVert i) (p.getVert j)) :
      False := by
    obtain ⟨s, hs⟩ := subwalk i j (by omega) hj.le
    obtain ⟨r, hr⟩ := complWalk i j (by omega) hj.le
    let c1 := s.concat hadj.symm
    let c2 := r.concat hadj
    have ho : Odd (c1.length + c2.length) := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + 1, by
        rw [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_concat, hs, hr]; omega⟩
    rcases odd_split c1 c2 ho with hle | hle <;>
      [rw [SimpleGraph.Walk.length_concat, hs] at hle;
        rw [SimpleGraph.Walk.length_concat, hr] at hle] <;> omega
  have key {a b : Fin p.length} (hab : (b - a).val = 1) :
      G.Adj (p.getVert a.val) (p.getVert b.val) := by
    rcases Nat.lt_or_ge b.val a.val with hlt | hge
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hab
      rw [show a.val = p.length - 1 by omega, show b.val = 0 by omega,
        SimpleGraph.Walk.getVert_zero]
      exact p.adj_penultimate (SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega))
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at hab
      exact (show b.val = a.val + 1 by omega) ▸ p.adj_getVert_succ a.isLt
  refine ⟨⟨fun i ↦ p.getVert i.val, hinj⟩, fun {i j} ↦
    ⟨fun hadj ↦ ?_,
      fun hcg ↦ (SimpleGraph.cycleGraph_adj'.mp hcg).elim (fun h ↦ (key h).symm) key⟩⟩
  have hne : i ≠ j := fun h ↦ hadj.ne (congrArg (fun k : Fin p.length ↦ p.getVert k.val) h)
  rw [SimpleGraph.cycleGraph_adj']
  wlog hlt : i.val < j.val generalizing i j
  · exact (this hadj.symm hne.symm
      (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hne)))).symm
  by_cases h1 : j.val = i.val + 1
  · exact .inr (by rw [Fin.sub_val_of_le (Fin.le_def.mpr hlt.le)]; omega)
  · exact if hclose : i.val = 0 ∧ j.val + 1 = p.length then
      .inl (by rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)]; omega)
    else False.elim (hno_chord i.val j.val (by omega) j.isLt hclose hadj)

/-- Every non-bipartite simple graph on an arbitrary (possibly infinite) vertex type contains an
induced odd cycle `SimpleGraph.cycleGraph (2 * k + 1) ↪g G` for some `k ≥ 1`. -/
theorem exists_cycleGraph_odd_embedding_of_not_isBipartite {G : SimpleGraph V}
    (hnb : ¬ G.IsBipartite) :
    ∃ k : ℕ, 1 ≤ k ∧ Nonempty (SimpleGraph.cycleGraph (2 * k + 1) ↪g G) := by
  rw [SimpleGraph.isBipartite_iff_forall_walk_even_length] at hnb
  push Not at hnb
  obtain ⟨u0, p0, hp0⟩ := hnb
  obtain ⟨k0, hk0⟩ := hp0
  classical
  let P (k : ℕ) : Prop := ∃ (u : V) (p : G.Walk u u), p.length = 2 * k + 1
  have hex : ∃ k, P k := ⟨k0, u0, p0, hk0⟩
  let k : ℕ := Nat.find hex
  obtain ⟨u, p, hlen⟩ : P k := Nat.find_spec hex
  have hk_ge : 1 ≤ k := by
    by_contra hk0
    rw [show k = 0 by omega] at hlen
    rcases p with _ | ⟨hadj, _ | _⟩
    · simp at hlen
    · exact absurd rfl hadj.ne
    · simp only [SimpleGraph.Walk.length_cons] at hlen; omega
  let emb : SimpleGraph.cycleGraph p.length ↪g G := cycleGraphEmbeddingOfMinimalOddWalk p ⟨k, hlen⟩
    fun {w} q ⟨m, hm⟩ ↦ by have := Nat.find_min' hex ⟨w, q, hm⟩; omega
  exact ⟨k, hk_ge, ⟨hlen ▸ emb⟩⟩

/-- Every non-bipartite simple graph `G` yields an induced embedding
`mycielski (SimpleGraph.cycleGraph (2 * k + 1)) ↪g mycielski G` for some `k ≥ 1`. -/
theorem exists_mycielski_cycleGraph_odd_embedding_of_not_isBipartite {G : SimpleGraph V}
    (hnb : ¬ G.IsBipartite) :
    ∃ k : ℕ, 1 ≤ k ∧
      Nonempty (mycielski (SimpleGraph.cycleGraph (2 * k + 1)) ↪g mycielski G) := by
  obtain ⟨k, hk, ⟨f⟩⟩ := exists_cycleGraph_odd_embedding_of_not_isBipartite hnb
  exact ⟨k, hk, ⟨mycielskiMap f⟩⟩

/-- Every non-bipartite simple graph `G` yields an induced embedding
`extMycielski (SimpleGraph.cycleGraph (2 * k + 1)) ↪g extMycielski G` for some `k ≥ 1`. -/
theorem exists_extMycielski_cycleGraph_odd_embedding_of_not_isBipartite {G : SimpleGraph V}
    (hnb : ¬ G.IsBipartite) :
    ∃ k : ℕ, 1 ≤ k ∧
      Nonempty (extMycielski (SimpleGraph.cycleGraph (2 * k + 1)) ↪g extMycielski G) := by
  obtain ⟨k, hk, ⟨f⟩⟩ := exists_cycleGraph_odd_embedding_of_not_isBipartite hnb
  exact ⟨k, hk, ⟨extMycielskiMap f⟩⟩

end OddCycleExtraction

end Papers.arxiv_2408_05066
