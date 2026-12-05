module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dhruv Mubayi, Jacques Verstraete, "On the order of Erdős-Rogers functions", arXiv:2401.02548
(2024-01-04), https://arxiv.org/abs/2401.02548. Original paper copyright (c) 2024 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# The Erdős–Rogers Function and Clique-Free Induced Subgraphs

Foundational definitions and structural API for the Erdős–Rogers function `erdosRogers`
and the existence predicate `HasCliqueFreeSubgraph` for `s`-clique-free induced subgraphs of
prescribed order, together with induced-subgraph clique bridges and small-order exact evaluations.

## Main declarations

* **Induced-subgraph and clique bridges**:
  - `Papers.arxiv_2401_02548.induce_cliqueFree_iff`: equivalence between
    `(G.induce (X : Set V)).CliqueFree s` and the absence of `s`-element cliques of `G` in `X`.
  - `Papers.arxiv_2401_02548.not_induce_cliqueFree_of_isClique`: witness negation of
    `(G.induce (X : Set V)).CliqueFree s` from an `s`-clique `Y ⊆ X` of `G`.
  - `Papers.arxiv_2401_02548.cliqueFree_of_le`: subgraph monotonicity of
    `SimpleGraph.CliqueFree`.
  - `Papers.arxiv_2401_02548.cliqueFree_induce_subset`: downward hereditary property of induced
    clique-freeness under finset inclusion `Y ⊆ X`.
* **Clique-free induced subgraphs**:
  - `Papers.arxiv_2401_02548.HasCliqueFreeSubgraph`: `HasCliqueFreeSubgraph G s m` holds if `G`
    admits an `m`-vertex induced subgraph that is `K_s`-free.
  - `Papers.arxiv_2401_02548.hasCliqueFreeSubgraph_def`,
    `Papers.arxiv_2401_02548.hasCliqueFreeSubgraph_iff`: definitional and `simp`-normal
    unfolding lemmas.
  - `Papers.arxiv_2401_02548.hasCliqueFreeSubgraph_card_le`: cardinality bound
    `m ≤ Fintype.card V`.
  - `Papers.arxiv_2401_02548.hasCliqueFreeSubgraph_anti`: preservation under passing to subgraphs
    `G₁ ≤ G₂`.
  - `Papers.arxiv_2401_02548.hasCliqueFreeSubgraph_map_embedding`,
    `Papers.arxiv_2401_02548.iso_hasCliqueFreeSubgraph`,
    `Papers.arxiv_2401_02548.iso_hasCliqueFreeSubgraph_iff`: pushforward along graph embeddings
    and invariance under graph isomorphism `G₁ ≃g G₂`.
  - `Papers.arxiv_2401_02548.hasCliqueFreeSubgraph_mono_right`: downward monotonicity in the
    target size `m`.
  - `Papers.arxiv_2401_02548.hasCliqueFreeSubgraph_zero`,
    `Papers.arxiv_2401_02548.hasCliqueFreeSubgraph_of_lt`,
    `Papers.arxiv_2401_02548.hasCliqueFreeSubgraph_of_le_min`: trivial existence at `m = 0` and
    for `m ≤ min (Fintype.card V) (s - 1)` when `1 ≤ s`.
* **The Erdős–Rogers function**:
  - `Papers.arxiv_2401_02548.erdosRogers`: `erdosRogers s n` is the maximum `m ≤ n` such that
    every `n`-vertex `K_{s + 1}`-free simple graph contains an `m`-vertex `K_s`-free induced
    subgraph.
  - `Papers.arxiv_2401_02548.erdosRogers_def`, `Papers.arxiv_2401_02548.erdosRogers_le_self`,
    `Papers.arxiv_2401_02548.erdosRogers_zero_right`,
    `Papers.arxiv_2401_02548.erdosRogers_one_left`: definitional unfolding, trivial upper bound,
    and boundary values.
  - `Papers.arxiv_2401_02548.erdosRogers_spec_fin`,
    `Papers.arxiv_2401_02548.erdosRogers_spec`: realization of `erdosRogers` on every `n`-vertex
    `K_{s + 1}`-free graph over `Fin n` and over any finite vertex type `V` with
    `Fintype.card V = n`.
  - `Papers.arxiv_2401_02548.erdosRogers_le_iff`,
    `Papers.arxiv_2401_02548.erdosRogers_mono_right`,
    `Papers.arxiv_2401_02548.erdosRogers_lt_of_exists_graph`,
    `Papers.arxiv_2401_02548.erdosRogers_le_of_exists_graph`,
    `Papers.arxiv_2401_02548.min_sub_one_le_erdosRogers`: extremal characterization, monotonicity
    in `n`, witness-graph upper bounds, and trivial lower bound `min n (s - 1) ≤ erdosRogers s n`.
* **Exact small values**:
  - `Papers.arxiv_2401_02548.erdosRogers_two_one`: `erdosRogers 2 1 = 1`.
  - `Papers.arxiv_2401_02548.erdosRogers_two_two`: `erdosRogers 2 2 = 1`.
  - `Papers.arxiv_2401_02548.erdosRogers_two_three`: `erdosRogers 2 3 = 2`.

## Source correspondence

* `ErdosRogers-revised.tex` (`arXiv:2401.02548`), Abstract
  (lines 80–82), Section 1 (`Introduction`, lines 94–95), and `Notation` (lines 119–120):
  `HasCliqueFreeSubgraph`, `erdosRogers`, and their structural API.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_02548

open SimpleGraph

/-! ### 1. Induced-Subgraph and Clique-Copy Bridges -/

section Bridges

/-- An induced subgraph `G.induce (X : Set V)` is `s`-clique-free if and only if `X` contains no
`s`-element clique of `G`. -/
theorem induce_cliqueFree_iff {V : Type*} {G : SimpleGraph V} {X : Finset V} {s : ℕ} :
    (G.induce (X : Set V)).CliqueFree s ↔
      ∀ Y : Finset V, Y ⊆ X → Y.card = s → ¬ G.IsClique (Y : Set V) := by
  rw [cliqueFree_induce_iff]
  refine ⟨fun h Y hYX hYs hc ↦ h (Finset.coe_subset.mpr hYX) ⟨hc, hYs⟩, fun h Y hYX hYc ↦ ?_⟩
  exact h Y (Finset.coe_subset.mp hYX) hYc.card_eq hYc.isClique

/-- A subgraph `H ≤ G` of a `k`-clique-free simple graph `G` is also `k`-clique-free. -/
theorem cliqueFree_of_le {V : Type*} {H G : SimpleGraph V} {k : ℕ} (hHG : H ≤ G)
    (hG : G.CliqueFree k) : H.CliqueFree k :=
  hG.anti hHG

/-- Induced clique-freeness is hereditary downward under finset inclusion `Y ⊆ X`. -/
theorem cliqueFree_induce_subset {V : Type*} {G : SimpleGraph V} {X Y : Finset V} {s : ℕ}
    (hX : (G.induce (X : Set V)).CliqueFree s) (hYX : Y ⊆ X) :
    (G.induce (Y : Set V)).CliqueFree s := by
  rw [induce_cliqueFree_iff] at hX ⊢
  exact fun Z hZY hZs hc ↦ hX Z (hZY.trans hYX) hZs hc

/-- If `Y ⊆ X` is an `s`-clique of `G`, then `G.induce (X : Set V)` is not `s`-clique-free. -/
theorem not_induce_cliqueFree_of_isClique {V : Type*} {G : SimpleGraph V} {X Y : Finset V}
    {s : ℕ} (hYX : Y ⊆ X) (hYs : Y.card = s) (hc : G.IsClique (Y : Set V)) :
    ¬ (G.induce (X : Set V)).CliqueFree s := by
  rw [induce_cliqueFree_iff]
  exact fun h ↦ h Y hYX hYs hc

end Bridges

/-! ### 2. Clique-Free Induced Subgraphs -/

section HasCliqueFreeSubgraph

/-- `HasCliqueFreeSubgraph G s m` asserts that `G` contains an `m`-element vertex subset `X` whose
induced subgraph `G.induce (X : Set V)` is `K_s`-free. -/
def HasCliqueFreeSubgraph {V : Type*} (G : SimpleGraph V) (s m : ℕ) : Prop :=
  ∃ X : Finset V, X.card = m ∧ (G.induce (X : Set V)).CliqueFree s

/-- Definitional unfolding of `HasCliqueFreeSubgraph`. -/
lemma hasCliqueFreeSubgraph_def {V : Type*} (G : SimpleGraph V) (s m : ℕ) :
    HasCliqueFreeSubgraph G s m =
      (∃ X : Finset V, X.card = m ∧ (G.induce (X : Set V)).CliqueFree s) := rfl

/-- Characterization of `HasCliqueFreeSubgraph` in terms of induced subgraphs. -/
@[simp, grind =]
lemma hasCliqueFreeSubgraph_iff {V : Type*} {G : SimpleGraph V} {s m : ℕ} :
    HasCliqueFreeSubgraph G s m ↔
      ∃ X : Finset V, X.card = m ∧ (G.induce (X : Set V)).CliqueFree s := Iff.rfl

/-- Any `m`-vertex `K_s`-free induced subgraph in a finite graph has `m ≤ Fintype.card V`. -/
theorem hasCliqueFreeSubgraph_card_le {V : Type*} [Fintype V] {G : SimpleGraph V} {s m : ℕ}
    (h : HasCliqueFreeSubgraph G s m) : m ≤ Fintype.card V := by
  obtain ⟨X, rfl, -⟩ := h
  exact Finset.card_le_univ X

/-- Having an `m`-vertex `K_s`-free induced subgraph is preserved under passing to a subgraph
`G₁ ≤ G₂`. -/
theorem hasCliqueFreeSubgraph_anti {V : Type*} {G₁ G₂ : SimpleGraph V} {s m : ℕ}
    (hle : G₁ ≤ G₂) (h : HasCliqueFreeSubgraph G₂ s m) :
    HasCliqueFreeSubgraph G₁ s m := by
  obtain ⟨X, hX, hcf⟩ := h
  exact ⟨X, hX, cliqueFree_of_le (comap_monotone _ hle) hcf⟩

/-- Pushing forward an `m`-vertex `K_s`-free induced subgraph along a graph embedding `G₁ ↪g G₂`. -/
theorem hasCliqueFreeSubgraph_map_embedding {V W : Type*} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {s m : ℕ} (f : G₁ ↪g G₂) (h : HasCliqueFreeSubgraph G₁ s m) :
    HasCliqueFreeSubgraph G₂ s m := by
  classical
  obtain ⟨X, hX, hcf⟩ := h
  refine ⟨X.map f.toEmbedding, by rw [Finset.card_map, hX], ?_⟩
  rw [induce_cliqueFree_iff] at hcf ⊢
  intro Z hZX hZs hc
  let Z₀ : Finset V := Z.preimage f.toEmbedding f.injective.injOn
  have hZ₀map : Z₀.map f.toEmbedding = Z := by
    ext w
    simp only [Z₀, Finset.mem_map, Finset.mem_preimage, RelEmbedding.coe_toEmbedding]
    exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ hv, fun hw ↦ by
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp (hZX hw)
      exact ⟨v, hw, rfl⟩⟩
  have hZ₀X : Z₀ ⊆ X := by
    intro v hv
    have hfv : f v ∈ X.map f.toEmbedding := hZX (Finset.mem_preimage.mp hv)
    obtain ⟨u, hu, huv⟩ := Finset.mem_map.mp hfv
    exact f.injective huv ▸ hu
  have hZ₀s : Z₀.card = s := by
    rw [← Finset.card_map f.toEmbedding, hZ₀map, hZs]
  have hc₀ : G₁.IsClique (Z₀ : Set V) := by
    intro u hu v hv huv
    have hfu : f u ∈ (Z : Set W) := Finset.mem_preimage.mp hu
    have hfv : f v ∈ (Z : Set W) := Finset.mem_preimage.mp hv
    exact f.map_adj_iff.mp (hc hfu hfv (f.injective.ne huv))
  exact hcf Z₀ hZ₀X hZ₀s hc₀

/-- Transfer of `HasCliqueFreeSubgraph` along a graph isomorphism `G₁ ≃g G₂`. -/
theorem iso_hasCliqueFreeSubgraph {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) {s m : ℕ} (h : HasCliqueFreeSubgraph G₁ s m) :
    HasCliqueFreeSubgraph G₂ s m :=
  hasCliqueFreeSubgraph_map_embedding e.toEmbedding h

/-- Invariance of `HasCliqueFreeSubgraph` under graph isomorphism `G₁ ≃g G₂`. -/
theorem iso_hasCliqueFreeSubgraph_iff {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) {s m : ℕ} :
    HasCliqueFreeSubgraph G₁ s m ↔ HasCliqueFreeSubgraph G₂ s m :=
  ⟨iso_hasCliqueFreeSubgraph e, iso_hasCliqueFreeSubgraph e.symm⟩

/-- Downward monotonicity of `HasCliqueFreeSubgraph` in the subgraph order `m`. -/
theorem hasCliqueFreeSubgraph_mono_right {V : Type*} {G : SimpleGraph V} {s m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (h : HasCliqueFreeSubgraph G s m₂) :
    HasCliqueFreeSubgraph G s m₁ := by
  obtain ⟨X, hX, hcf⟩ := h
  obtain ⟨Y, hYX, hY⟩ := Finset.exists_subset_card_eq (hm.trans_eq hX.symm)
  exact ⟨Y, hY, cliqueFree_induce_subset hcf hYX⟩

/-- Every graph has an empty (`0`-vertex) `K_s`-free induced subgraph whenever `1 ≤ s`. -/
theorem hasCliqueFreeSubgraph_zero {V : Type*} (G : SimpleGraph V) {s : ℕ} (hs : 1 ≤ s) :
    HasCliqueFreeSubgraph G s 0 := by
  refine ⟨∅, Finset.card_empty, ?_⟩
  rw [Finset.coe_empty, cliqueFree_induce_iff, cliqueFreeOn_empty]
  omega

/-- Every finite graph has an `m`-vertex `K_s`-free induced subgraph whenever `m ≤ Fintype.card V`
and `m < s`. -/
theorem hasCliqueFreeSubgraph_of_lt {V : Type*} [Fintype V] (G : SimpleGraph V) {s m : ℕ}
    (hmV : m ≤ Fintype.card V) (hms : m < s) : HasCliqueFreeSubgraph G s m := by
  obtain ⟨X, -, hX⟩ := Finset.exists_subset_card_eq (Finset.card_univ (α := V) ▸ hmV)
  refine ⟨X, hX, ?_⟩
  rw [cliqueFree_induce_iff]
  exact cliqueFreeOn_of_card_lt G (hX.symm ▸ hms)

/-- Every finite graph has an `m`-vertex `K_s`-free induced subgraph whenever `1 ≤ s` and
`m ≤ min (Fintype.card V) (s - 1)`. -/
theorem hasCliqueFreeSubgraph_of_le_min {V : Type*} [Fintype V] (G : SimpleGraph V) {s m : ℕ}
    (hs : 1 ≤ s) (hm : m ≤ min (Fintype.card V) (s - 1)) :
    HasCliqueFreeSubgraph G s m :=
  hasCliqueFreeSubgraph_of_lt G (hm.trans (min_le_left _ _))
    (Nat.lt_of_le_of_lt (hm.trans (min_le_right _ _)) (Nat.sub_lt hs Nat.zero_lt_one))

end HasCliqueFreeSubgraph

/-! ### 3. The Erdős–Rogers Function -/

section ErdosRogers

/-- The Erdős–Rogers function `erdosRogers s n` (`f_s(n)`): the maximum integer `m ≤ n` such that
every `n`-vertex `K_{s + 1}`-free simple graph contains an `m`-vertex `K_s`-free induced
subgraph. -/
noncomputable def erdosRogers (s n : ℕ) : ℕ :=
  sSup {m : ℕ | m ≤ n ∧ ∀ G : SimpleGraph (Fin n), G.CliqueFree (s + 1) →
    HasCliqueFreeSubgraph G s m}

/-- Definitional unfolding of `erdosRogers`. -/
lemma erdosRogers_def (s n : ℕ) :
    erdosRogers s n =
      sSup {m : ℕ | m ≤ n ∧ ∀ G : SimpleGraph (Fin n), G.CliqueFree (s + 1) →
        HasCliqueFreeSubgraph G s m} := rfl

private lemma bddAbove_erdosRogersSet (s n : ℕ) :
    BddAbove {m : ℕ | m ≤ n ∧ ∀ G : SimpleGraph (Fin n), G.CliqueFree (s + 1) →
      HasCliqueFreeSubgraph G s m} :=
  ⟨n, fun _ hm ↦ hm.1⟩

private lemma zero_mem_erdosRogersSet {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    0 ∈ {m : ℕ | m ≤ n ∧ ∀ G : SimpleGraph (Fin n), G.CliqueFree (s + 1) →
      HasCliqueFreeSubgraph G s m} :=
  ⟨Nat.zero_le n, fun G _ ↦ hasCliqueFreeSubgraph_zero G hs⟩

/-- The trivial upper bound `erdosRogers s n ≤ n`. -/
theorem erdosRogers_le_self (s n : ℕ) : erdosRogers s n ≤ n := by
  rw [erdosRogers_def]
  exact csSup_le' fun _ hm ↦ hm.1

/-- Evaluation on the empty graph: `erdosRogers s 0 = 0`. -/
@[simp]
theorem erdosRogers_zero_right (s : ℕ) : erdosRogers s 0 = 0 :=
  Nat.eq_zero_of_le_zero (erdosRogers_le_self s 0)

/-- Degenerate `s = 1` case: `erdosRogers 1 n = 0` since any `1`-vertex graph contains `K₁`. -/
@[simp]
theorem erdosRogers_one_left (n : ℕ) : erdosRogers 1 n = 0 := by
  rw [erdosRogers_def]
  refine Nat.eq_zero_of_le_zero (csSup_le' fun m hm ↦ ?_)
  by_contra! hm0
  obtain ⟨X, hX, hcf⟩ := hm.2 (⊥ : SimpleGraph (Fin n)) (cliqueFree_bot le_rfl)
  rw [cliqueFree_one, isEmpty_subtype] at hcf
  have hne : X.Nonempty := Finset.card_pos.mp (hX.symm ▸ hm0)
  exact hcf hne.choose hne.choose_spec

/-- Attainment of `erdosRogers s n` on every `K_{s + 1}`-free graph on `Fin n` when `1 ≤ s`. -/
theorem erdosRogers_spec_fin {s n : ℕ} (hs : 1 ≤ s) {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree (s + 1)) : HasCliqueFreeSubgraph G s (erdosRogers s n) := by
  have hmem := Nat.sSup_mem ⟨0, zero_mem_erdosRogersSet hs n⟩ (bddAbove_erdosRogersSet s n)
  exact hmem.2 G hG

/-- Attainment of `erdosRogers s n` on every `K_{s + 1}`-free graph over any finite vertex type
`V` with `Fintype.card V = n` when `1 ≤ s`. -/
theorem erdosRogers_spec {s n : ℕ} (hs : 1 ≤ s) {V : Type*} [Fintype V]
    (hn : Fintype.card V = n) {G : SimpleGraph V} (hG : G.CliqueFree (s + 1)) :
    HasCliqueFreeSubgraph G s (erdosRogers s n) := by
  have hG' : (G.overFin hn).CliqueFree (s + 1) :=
    hG.comap (G.overFinIso hn).symm.isContained
  exact iso_hasCliqueFreeSubgraph (G.overFinIso hn).symm (erdosRogers_spec_fin hs hG')

/-- Extremal characterization of `erdosRogers s n` for `1 ≤ s` and `m ≤ n`. -/
theorem erdosRogers_le_iff {s n m : ℕ} (hs : 1 ≤ s) (hm : m ≤ n) :
    m ≤ erdosRogers s n ↔
      ∀ G : SimpleGraph (Fin n), G.CliqueFree (s + 1) → HasCliqueFreeSubgraph G s m := by
  refine ⟨fun h G hG ↦ hasCliqueFreeSubgraph_mono_right h (erdosRogers_spec_fin hs hG), fun h ↦ ?_⟩
  rw [erdosRogers_def]
  exact le_csSup (bddAbove_erdosRogersSet s n) ⟨hm, h⟩

/-- Monotonicity of `erdosRogers s n` in the vertex count `n` when `1 ≤ s`. -/
theorem erdosRogers_mono_right {s n₁ n₂ : ℕ} (hs : 1 ≤ s) (hn : n₁ ≤ n₂) :
    erdosRogers s n₁ ≤ erdosRogers s n₂ := by
  rw [erdosRogers_le_iff hs ((erdosRogers_le_self s n₁).trans hn)]
  intro G hG
  let emb : G.comap (Fin.castLEEmb hn) ↪g G := Embedding.comap (Fin.castLEEmb hn) G
  have hsub : (G.comap (Fin.castLEEmb hn)).CliqueFree (s + 1) := hG.comap emb.isContained
  exact hasCliqueFreeSubgraph_map_embedding emb (erdosRogers_spec_fin hs hsub)

/-- Witness-graph strict upper bound: if a `K_{s + 1}`-free graph on `n` vertices has no
`m`-vertex `K_s`-free induced subgraph, then `erdosRogers s n < m`. -/
theorem erdosRogers_lt_of_exists_graph {s n m : ℕ} (hs : 1 ≤ s) {V : Type*} [Fintype V]
    (hn : Fintype.card V = n) {G : SimpleGraph V} (hG : G.CliqueFree (s + 1))
    (hno : ∀ X : Finset V, X.card = m → ¬ (G.induce (X : Set V)).CliqueFree s) :
    erdosRogers s n < m := by
  by_contra! hm
  obtain ⟨X, hX, hcf⟩ := hasCliqueFreeSubgraph_mono_right hm (erdosRogers_spec hs hn hG)
  exact hno X hX hcf

/-- Witness-graph upper bound: if a `K_{s + 1}`-free graph on `n` vertices has no `m`-vertex
`K_s`-free induced subgraph, then `erdosRogers s n ≤ m`. -/
theorem erdosRogers_le_of_exists_graph {s n m : ℕ} (hs : 1 ≤ s) {V : Type*} [Fintype V]
    (hn : Fintype.card V = n) {G : SimpleGraph V} (hG : G.CliqueFree (s + 1))
    (hno : ∀ X : Finset V, X.card = m → ¬ (G.induce (X : Set V)).CliqueFree s) :
    erdosRogers s n ≤ m :=
  (erdosRogers_lt_of_exists_graph hs hn hG hno).le

/-- Trivial lower bound: `min n (s - 1) ≤ erdosRogers s n` whenever `1 ≤ s`. -/
theorem min_sub_one_le_erdosRogers {s n : ℕ} (hs : 1 ≤ s) :
    min n (s - 1) ≤ erdosRogers s n := by
  rw [erdosRogers_le_iff hs (min_le_left n (s - 1))]
  intro G _
  exact hasCliqueFreeSubgraph_of_le_min G hs (by simp [Fintype.card_fin])

end ErdosRogers

/-! ### 4. Small Exact Evaluations -/

section SmallValues

/-- Exact evaluation `erdosRogers 2 1 = 1`. -/
theorem erdosRogers_two_one : erdosRogers 2 1 = 1 := by
  refine le_antisymm (erdosRogers_le_self 2 1) ?_
  simpa using min_sub_one_le_erdosRogers (s := 2) (n := 1) (by omega)

/-- Exact evaluation `erdosRogers 2 2 = 1`. -/
theorem erdosRogers_two_two : erdosRogers 2 2 = 1 := by
  have hlow : 1 ≤ erdosRogers 2 2 := by
    simpa using min_sub_one_le_erdosRogers (s := 2) (n := 2) (by omega)
  have hup : erdosRogers 2 2 ≤ 1 := by
    refine Nat.lt_succ_iff.mp
      (erdosRogers_lt_of_exists_graph (s := 2) (n := 2) (m := 2) (V := Fin 2)
        (by omega) (Fintype.card_fin 2) (G := ⊤)
        (cliqueFree_of_card_lt (by simp)) fun X hX ↦
          not_induce_cliqueFree_of_isClique Finset.Subset.rfl hX (IsClique.top _))
  omega

/-- Exact evaluation `erdosRogers 2 3 = 2`. -/
theorem erdosRogers_two_three : erdosRogers 2 3 = 2 := by
  have hlow : 2 ≤ erdosRogers 2 3 := by
    rw [erdosRogers_le_iff (s := 2) (n := 3) (m := 2) (by omega) (by omega)]
    intro G hG
    have hntop : G ≠ ⊤ := by
      rintro rfl
      exact hG Finset.univ ⟨IsClique.top _, by simp⟩
    have hnotc : ¬ G.IsClique Set.univ := by simpa [isClique_univ] using hntop
    rw [not_isClique_iff] at hnotc
    obtain ⟨u, v, huv, hnuv⟩ := hnotc
    refine ⟨{u.1, v.1}, Finset.card_pair (Subtype.coe_ne_coe.mpr huv), ?_⟩
    rw [cliqueFree_induce_iff, cliqueFreeOn_two, Finset.coe_insert, Finset.coe_singleton]
    rintro x (rfl | rfl) y (rfl | rfl) hxy
    · exact (hxy rfl).elim
    · exact hnuv
    · exact fun hadj ↦ hnuv hadj.symm
    · exact (hxy rfl).elim
  have hup : erdosRogers 2 3 ≤ 2 := by
    let G : SimpleGraph (Fin 3) := edge 0 1
    have hGcf : G.CliqueFree 3 := by
      intro t ht
      have hsub : t = Finset.univ :=
        Finset.eq_univ_of_card t (by simpa [Fintype.card_fin] using ht.card_eq)
      have hadj : G.Adj 0 2 := ht.isClique (by simp [hsub]) (by simp [hsub]) (by decide)
      simp [G, edge_adj] at hadj
    have hno : ∀ X : Finset (Fin 3), X.card = 3 → ¬ (G.induce (X : Set (Fin 3))).CliqueFree 2 := by
      intro X hX
      have hXuniv : X = Finset.univ :=
        Finset.eq_univ_of_card X (by simpa [Fintype.card_fin] using hX)
      refine not_induce_cliqueFree_of_isClique (by simp [hXuniv])
        (Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)) ?_
      rw [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
      intro _
      simp [G, edge_adj]
    exact Nat.lt_succ_iff.mp
      (erdosRogers_lt_of_exists_graph (s := 2) (n := 3) (m := 3) (V := Fin 3)
        (by omega) (Fintype.card_fin 3) hGcf hno)
  omega

end SmallValues

end Papers.arxiv_2401_02548
