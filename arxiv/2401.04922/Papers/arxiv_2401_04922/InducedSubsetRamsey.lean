module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Gasarch, Gary Peng, "The Induced
   Bipartite Ramsey Theorem: An Exposition", arXiv:2401.04922, https://arxiv.org/abs/2401.04922.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04922.Defs
public import Mathlib.Data.Finset.Sort

/-!
# The Induced Bipartite Ramsey Theorem for Subset-Incidence Graphs $B_{a, b}$

This module formalizes Sections 4 and 5 of William Gasarch and Gary Peng, *The Induced Bipartite
Ramsey Theorem: An Exposition* (`arXiv:2401.04922`), under standard Lean axioms. It first
establishes subgraph containment $B_{n, k} \subseteq K_{n, \binom{n}{k}}$ and its specialization
$B_{4, 2} \subseteq K_{4, 6}$, deduces monochromatic subgraph copies of $B_{4, 2}$ in complete
bipartite graphs, and proves the structural impossibility of realizing $B_{4, 2}$ as an induced
subgraph of any complete bipartite graph $K_{A, B}$. It then constructs the three explicit induced
embeddings of $B_{4, 2}$ into $B_{9, 3}$ corresponding to the two-color homogeneous pair cases,
proves the induced $B_{4, 2}$ Ramsey theorem in $B_{R_{3, 6}(9), 3}$, and generalizes the
gap-insertion construction to establish the induced $B_{a, b}$ Ramsey theorem inside
$B_{R_{2b-1, 2\binom{2b-1}{b}}(ab+b-1),\, 2b-1}$ for all $1 \le b \le a$ as well as the degenerate
cases $b = 0$ and $a < b$.

## Main declarations

- `Papers.arxiv_2401_04922.subsetIncidenceGraph_isContained_completeBipartiteGraph`,
  `Papers.arxiv_2401_04922.subsetIncidenceGraph_four_two_isContained_completeBipartiteGraph`:
  subgraph containment of $B_{n, k}$ in $K_{n, \binom{n}{k}}$ and $B_{4, 2}$ in $K_{4, 6}$.
- `Papers.arxiv_2401_04922.exists_subgraph_mono_subsetIncidenceGraph_four_two`:
  existence of non-induced monochromatic copies of $B_{4, 2}$ in $2$-colored complete bipartite
  graphs.
- Induced obstruction for $B_{4, 2}$ in complete bipartite graphs $K_{A, B}$:
  `isEmpty_embedding_subsetIncidenceGraph_four_two_completeBipartiteGraph`,
  `not_isIndContained_subsetIncidenceGraph_four_two_completeBipartiteGraph`, and
  `not_hasInducedMonoCopy_subsetIncidenceGraph_four_two_completeBipartiteGraph`.
- `Papers.arxiv_2401_04922.figFourThreeEmbedding`,
  `Papers.arxiv_2401_04922.figFourFourEmbedding`,
  `Papers.arxiv_2401_04922.figFourFiveEmbedding`: explicit induced embeddings
  $B_{4, 2} \hookrightarrow_g B_{9, 3}$ for the three homogeneous index pairs in $B_{9, 3}$.
- `Papers.arxiv_2401_04922.induced_subsetIncidenceGraph_four_two_explicit`,
  `Papers.arxiv_2401_04922.exists_induced_subsetIncidenceGraph_four_two`: explicit and existential
  induced Ramsey theorems for $B_{4, 2}$ inside $B_{R_{3, 6}(9), 3}$.
- `Papers.arxiv_2401_04922.induced_subsetIncidenceGraph_explicit`,
  `Papers.arxiv_2401_04922.exists_induced_subsetIncidenceGraph`,
  `Papers.arxiv_2401_04922.exists_induced_subsetIncidenceGraph_all`: explicit and existential
  induced Ramsey theorems for general $B_{a, b}$.

## Source correspondence

Corresponds to Sections 4 and 5 (`main.tex`, lines 329–653) of `arXiv:2401.04922`:
- Section 4 opening observations and Figure 4.1 (`\label{fig:want}`, lines 331–409):
  `subsetIncidenceGraph_isContained_completeBipartiteGraph`,
  `subsetIncidenceGraph_four_two_isContained_completeBipartiteGraph`,
  `subgraph_mono_subsetIncidenceGraph_four_two_explicit`,
  `exists_subgraph_mono_subsetIncidenceGraph_four_two`,
  `isEmpty_embedding_subsetIncidenceGraph_four_two_completeBipartiteGraph`,
  `not_isIndContained_subsetIncidenceGraph_four_two_completeBipartiteGraph`,
  `not_hasInducedMonoCopy_subsetIncidenceGraph_four_two_completeBipartiteGraph`.
- Section 4, Figure 4.2, Figures 4.3–4.5, and Theorem 4.1 (`\label{th:IndB42}`,
  lines 411–627): `figFourThreeEmbedding`, `figFourFourEmbedding`, `figFourFiveEmbedding`,
  `hasInducedMonoCopy_of_figFourThree`, `hasInducedMonoCopy_of_figFourFour`,
  `hasInducedMonoCopy_of_figFourFive`, `induced_subsetIncidenceGraph_four_two_explicit`,
  `exists_induced_subsetIncidenceGraph_four_two`.
- Section 5, Theorem 5.1 (`\label{th:IndBab}`, lines 630–653):
  `induced_subsetIncidenceGraph_explicit`, `exists_induced_subsetIncidenceGraph`,
  and the unconditional extension `exists_induced_subsetIncidenceGraph_all`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped SimpleGraph

namespace Papers.arxiv_2401_04922

/-! ### 1. Subgraph Containment and Complete-Bipartite Induced Obstruction -/

section SubgraphContainmentAndObstruction

/-- Every subset-incidence graph $B_{n, k}$ is contained as a (not necessarily induced) subgraph of
the complete bipartite graph $K_{n, \binom{n}{k}}$. -/
theorem subsetIncidenceGraph_isContained_completeBipartiteGraph (n k : ℕ) :
    subsetIncidenceGraph n k ⊑ completeBipartiteGraph (Fin n) (Fin (n.choose k)) := by
  let eR : SubsetVertex n k ≃ Fin (n.choose k) :=
    Fintype.equivFinOfCardEq (card_subsetVertex n k)
  refine ⟨⟨⟨Sum.map id eR, fun {u v} hadj ↦ ?_⟩, ?_⟩⟩
  · cases u <;> cases v
    · exact absurd hadj not_subsetIncidenceGraph_adj_inl_inl
    · simp
    · simp
    · exact absurd hadj not_subsetIncidenceGraph_adj_inr_inr
  · exact Sum.map_injective.mpr ⟨Function.injective_id, eR.injective⟩

/-- The subset-incidence graph $B_{4, 2}$ is contained as a subgraph of $K_{4, 6}$. -/
theorem subsetIncidenceGraph_four_two_isContained_completeBipartiteGraph :
    subsetIncidenceGraph 4 2 ⊑ completeBipartiteGraph (Fin 4) (Fin 6) := by
  have hc : Nat.choose 4 2 = 6 := by decide
  refine (subsetIncidenceGraph_isContained_completeBipartiteGraph 4 2).trans
    ⟨⟨⟨Sum.map id (Fin.cast hc), fun {u v} hadj ↦ ?_⟩, ?_⟩⟩
  · cases u <;> cases v <;> simp_all
  · exact Sum.map_injective.mpr ⟨Function.injective_id, Fin.cast_injective hc⟩

/-- Every $2$-coloring of $K_{n \cdot 2^{2 \binom{n}{k}},\, 2 \binom{n}{k}}$ contains a
monochromatic subgraph copy of $B_{n, k}$. -/
theorem subgraph_mono_subsetIncidenceGraph_explicit (n k : ℕ)
    (col : (completeBipartiteGraph (Fin (n * 2 ^ (2 * n.choose k)))
      (Fin (2 * n.choose k))).EdgeLabeling (Fin 2)) :
    ∃ c : Fin 2, subsetIncidenceGraph n k ⊑ col.labelGraph c := by
  obtain ⟨c, hc⟩ := bipartite_ramsey_explicit n (n.choose k) col
  exact ⟨c, (subsetIncidenceGraph_isContained_completeBipartiteGraph n k).trans hc⟩

/-- Every $2$-coloring of $K_{4 \cdot 2^{12}, 12}$ contains a monochromatic subgraph copy of
$B_{4, 2}$. -/
theorem subgraph_mono_subsetIncidenceGraph_four_two_explicit
    (col : (completeBipartiteGraph (Fin (4 * 2 ^ 12)) (Fin 12)).EdgeLabeling (Fin 2)) :
    ∃ c : Fin 2, subsetIncidenceGraph 4 2 ⊑ col.labelGraph c := by
  obtain ⟨c, hc⟩ := bipartite_ramsey_explicit 4 6 col
  exact ⟨c, subsetIncidenceGraph_four_two_isContained_completeBipartiteGraph.trans hc⟩

/-- For any $n, k \in \mathbb{N}$, there exist $N, K \in \mathbb{N}$ such that every $2$-coloring
of $K_{N, K}$ contains a monochromatic subgraph copy of $B_{n, k}$. -/
theorem exists_subgraph_mono_subsetIncidenceGraph (n k : ℕ) :
    ∃ N K : ℕ, ∀ col : (completeBipartiteGraph (Fin N) (Fin K)).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, subsetIncidenceGraph n k ⊑ col.labelGraph c :=
  ⟨n * 2 ^ (2 * n.choose k), 2 * n.choose k, subgraph_mono_subsetIncidenceGraph_explicit n k⟩

/-- There exist $n, k \in \mathbb{N}$ such that every $2$-coloring of $K_{n, k}$ contains a
monochromatic subgraph copy of $B_{4, 2}$. -/
theorem exists_subgraph_mono_subsetIncidenceGraph_four_two :
    ∃ n k : ℕ, ∀ col : (completeBipartiteGraph (Fin n) (Fin k)).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, subsetIncidenceGraph 4 2 ⊑ col.labelGraph c :=
  ⟨4 * 2 ^ 12, 12, subgraph_mono_subsetIncidenceGraph_four_two_explicit⟩

/-- No induced graph embedding exists from $B_{4, 2}$ into any complete bipartite graph
$K_{A, B}$. -/
theorem isEmpty_embedding_subsetIncidenceGraph_four_two_completeBipartiteGraph (A B : Type*) :
    IsEmpty (subsetIncidenceGraph 4 2 ↪g completeBipartiteGraph A B) := by
  refine ⟨fun f ↦ ?_⟩
  let w : SubsetVertex 4 2 := ⟨{1, 2}, by decide⟩
  have h01 : ¬ (subsetIncidenceGraph 4 2).Adj (.inl 0) (.inl 1) :=
    not_subsetIncidenceGraph_adj_inl_inl
  have h1w : (subsetIncidenceGraph 4 2).Adj (.inl 1) (.inr w) := by
    rw [subsetIncidenceGraph_adj_inl_inr]
    decide
  have h0w : ¬ (subsetIncidenceGraph 4 2).Adj (.inl 0) (.inr w) := by
    rw [subsetIncidenceGraph_adj_inl_inr]
    decide
  rcases h0 : f (.inl 0) with a₀ | b₀ <;>
    rcases h1 : f (.inl 1) with a₁ | b₁ <;>
    rcases hw : f (.inr w) with aw | bw
  · have : ¬ (completeBipartiteGraph A B).Adj (f (.inl 1)) (f (.inr w)) := by
      simp [h1, hw]
    exact this (f.map_adj_iff.mpr h1w)
  · have : (completeBipartiteGraph A B).Adj (f (.inl 0)) (f (.inr w)) := by
      simp [h0, hw]
    exact h0w (f.map_adj_iff.mp this)
  · have : (completeBipartiteGraph A B).Adj (f (.inl 0)) (f (.inl 1)) := by
      simp [h0, h1]
    exact h01 (f.map_adj_iff.mp this)
  · have : (completeBipartiteGraph A B).Adj (f (.inl 0)) (f (.inl 1)) := by
      simp [h0, h1]
    exact h01 (f.map_adj_iff.mp this)
  · have : (completeBipartiteGraph A B).Adj (f (.inl 0)) (f (.inl 1)) := by
      simp [h0, h1]
    exact h01 (f.map_adj_iff.mp this)
  · have : (completeBipartiteGraph A B).Adj (f (.inl 0)) (f (.inl 1)) := by
      simp [h0, h1]
    exact h01 (f.map_adj_iff.mp this)
  · have : (completeBipartiteGraph A B).Adj (f (.inl 0)) (f (.inr w)) := by
      simp [h0, hw]
    exact h0w (f.map_adj_iff.mp this)
  · have : ¬ (completeBipartiteGraph A B).Adj (f (.inl 1)) (f (.inr w)) := by
      simp [h1, hw]
    exact this (f.map_adj_iff.mpr h1w)

/-- $B_{4, 2}$ is not an induced subgraph of any complete bipartite graph $K_{A, B}$. -/
theorem not_isIndContained_subsetIncidenceGraph_four_two_completeBipartiteGraph (A B : Type*) :
    ¬ subsetIncidenceGraph 4 2 ⊴ completeBipartiteGraph A B :=
  not_nonempty_iff.mpr (isEmpty_embedding_subsetIncidenceGraph_four_two_completeBipartiteGraph A B)

/-- No $2$-coloring of any complete bipartite graph $K_{A, B}$ admits an induced monochromatic
copy of $B_{4, 2}$. -/
theorem not_hasInducedMonoCopy_subsetIncidenceGraph_four_two_completeBipartiteGraph
    (A B : Type*) (col : (completeBipartiteGraph A B).EdgeLabeling (Fin 2)) (c : Fin 2) :
    ¬ HasInducedMonoCopy (completeBipartiteGraph A B) (subsetIncidenceGraph 4 2) col c := by
  rintro ⟨f, -⟩
  exact (isEmpty_embedding_subsetIncidenceGraph_four_two_completeBipartiteGraph A B).false f

end SubgraphContainmentAndObstruction

/-! ### 2. Restriction Embeddings and Explicit $B_{4, 2} \hookrightarrow_g B_{9, 3}$ Cases -/

section RestrictionAndFourTwo

private def mapSubsetVertex {s n : ℕ} (h : Fin s ↪ Fin n) (k : ℕ) :
    SubsetVertex s k ↪ SubsetVertex n k where
  toFun X := ⟨X.1.map h, (Finset.card_map h).trans X.2⟩
  inj' _ _ heq := Subtype.ext (Finset.map_inj.mp (congrArg Subtype.val heq))

/-- Induced graph embedding $B_{s, k} \hookrightarrow_g B_{n, k}$ induced by an injection
`h : Fin s ↪ Fin n` on the left vertex set. -/
def embeddingSubsetIncidenceOfLeft {s n : ℕ} (h : Fin s ↪ Fin n) (k : ℕ) :
    subsetIncidenceGraph s k ↪g subsetIncidenceGraph n k :=
  embeddingSubsetIncidenceGraph h (mapSubsetVertex h k) (fun x X ↦ by
    change h x ∈ X.1.map h ↔ x ∈ X.1
    simp)

@[simp]
theorem embeddingSubsetIncidenceOfLeft_apply_inl {s n : ℕ} (h : Fin s ↪ Fin n) (k : ℕ)
    (x : Fin s) :
    embeddingSubsetIncidenceOfLeft h k (.inl x) = .inl (h x) := by rfl

@[simp]
theorem embeddingSubsetIncidenceOfLeft_apply_inr {s n : ℕ} (h : Fin s ↪ Fin n) (k : ℕ)
    (X : SubsetVertex s k) :
    embeddingSubsetIncidenceOfLeft h k (.inr X) = .inr ⟨X.1.map h, by simp [X.2]⟩ := by rfl

private lemma orderEmbOfFin_pair_eq {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    (Y : {s : Finset α // s.card = 2}) (hY : Y.1 = {a, b}) :
    Y.1.orderEmbOfFin Y.2 0 = a ∧ Y.1.orderEmbOfFin Y.2 1 = b := by
  have hlt : Y.1.orderEmbOfFin Y.2 0 < Y.1.orderEmbOfFin Y.2 1 :=
    (Y.1.orderEmbOfFin Y.2).strictMono (by decide : (0 : Fin 2) < 1)
  have h0 : Y.1.orderEmbOfFin Y.2 0 ∈ ({a, b} : Finset α) := by
    rw [← hY]
    exact Y.1.orderEmbOfFin_mem Y.2 0
  have h1 : Y.1.orderEmbOfFin Y.2 1 ∈ ({a, b} : Finset α) := by
    rw [← hY]
    exact Y.1.orderEmbOfFin_mem Y.2 1
  rw [Finset.mem_insert, Finset.mem_singleton] at h0 h1
  rcases h0 with h0a | h0b <;> rcases h1 with h1a | h1b
  · exfalso; rw [h0a, h1a] at hlt; exact lt_irrefl a hlt
  · exact ⟨h0a, h1b⟩
  · exfalso; rw [h0b, h1a] at hlt; exact absurd hlt (not_lt_of_gt hab)
  · exfalso; rw [h0b, h1b] at hlt; exact lt_irrefl b hlt

private lemma mem_iff_eq_orderEmbOfFin_two {α : Type*} [LinearOrder α]
    (Y : {s : Finset α // s.card = 2}) (x : α) :
    x ∈ Y.1 ↔ x = Y.1.orderEmbOfFin Y.2 0 ∨ x = Y.1.orderEmbOfFin Y.2 1 := by
  constructor
  · intro hx
    have hmem : x ∈ Finset.univ.map (Y.1.orderEmbOfFin Y.2).toEmbedding := by
      rw [Finset.map_orderEmbOfFin_univ]
      exact hx
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp hmem
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr hi.symm
  · rintro (rfl | rfl)
    · exact Y.1.orderEmbOfFin_mem Y.2 0
    · exact Y.1.orderEmbOfFin_mem Y.2 1

private def leftFour (u : Fin 4) : Fin 9 := ⟨2 * u.1 + 1, by omega⟩

private lemma leftFour_strictMono : StrictMono leftFour := by
  intro u v huv
  change 2 * u.1 + 1 < 2 * v.1 + 1
  omega

private lemma leftFour_injective : Function.Injective leftFour :=
  leftFour_strictMono.injective

private lemma leftFour_mod_two (u : Fin 4) : (leftFour u).1 % 2 = 1 := by
  change (2 * u.1 + 1) % 2 = 1
  omega

private def rightFourSet (fill : Fin 4 → Fin 4 → Fin 9) (Y : SubsetVertex 4 2) :
    Finset (Fin 9) :=
  let eY := Y.1.orderEmbOfFin Y.2
  {leftFour (eY 0), leftFour (eY 1), fill (eY 0) (eY 1)}

private lemma rightFourSet_card (fill : Fin 4 → Fin 4 → Fin 9)
    (hfill : ∀ y₀ y₁, (fill y₀ y₁).1 % 2 = 0) (Y : SubsetVertex 4 2) :
    (rightFourSet fill Y).card = 3 := by
  let eY := Y.1.orderEmbOfFin Y.2
  have hlt : eY 0 < eY 1 := eY.strictMono (by decide : (0 : Fin 2) < 1)
  have h01 : leftFour (eY 0) ≠ leftFour (eY 1) :=
    fun h ↦ absurd (leftFour_injective h) (ne_of_lt hlt)
  have h0f : leftFour (eY 0) ≠ fill (eY 0) (eY 1) := by
    intro h
    have hmod := congrArg (fun z : Fin 9 ↦ z.1 % 2) h
    rw [leftFour_mod_two, hfill] at hmod
    omega
  have h1f : leftFour (eY 1) ≠ fill (eY 0) (eY 1) := by
    intro h
    have hmod := congrArg (fun z : Fin 9 ↦ z.1 % 2) h
    rw [leftFour_mod_two, hfill] at hmod
    omega
  change ({leftFour (eY 0), leftFour (eY 1), fill (eY 0) (eY 1)} : Finset (Fin 9)).card = 3
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h1f]
  · simp [h01, h0f]

private lemma leftFour_mem_rightFourSet_iff (fill : Fin 4 → Fin 4 → Fin 9)
    (hfill : ∀ y₀ y₁, (fill y₀ y₁).1 % 2 = 0) (u : Fin 4) (Y : SubsetVertex 4 2) :
    leftFour u ∈ rightFourSet fill Y ↔ u ∈ Y.1 := by
  let eY := Y.1.orderEmbOfFin Y.2
  have hne : leftFour u ≠ fill (eY 0) (eY 1) := by
    intro h
    have hmod := congrArg (fun z : Fin 9 ↦ z.1 % 2) h
    rw [leftFour_mod_two, hfill] at hmod
    omega
  change leftFour u ∈ ({leftFour (eY 0), leftFour (eY 1), fill (eY 0) (eY 1)} : Finset (Fin 9)) ↔
    u ∈ Y.1
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, leftFour_injective.eq_iff,
    leftFour_injective.eq_iff, or_iff_left hne, mem_iff_eq_orderEmbOfFin_two Y u]

private def figFourEmbeddingOfFill (fill : Fin 4 → Fin 4 → Fin 9)
    (hfill : ∀ y₀ y₁, (fill y₀ y₁).1 % 2 = 0) :
    subsetIncidenceGraph 4 2 ↪g subsetIncidenceGraph 9 3 :=
  embeddingSubsetIncidenceGraph
    ⟨leftFour, leftFour_injective⟩
    ⟨fun Y ↦ ⟨rightFourSet fill Y, rightFourSet_card fill hfill Y⟩, by
      intro Y₁ Y₂ heq
      ext u
      have hset : rightFourSet fill Y₁ = rightFourSet fill Y₂ := Subtype.ext_iff.mp heq
      rw [← leftFour_mem_rightFourSet_iff fill hfill u Y₁, hset,
        leftFour_mem_rightFourSet_iff fill hfill u Y₂]⟩
    (fun u Y ↦ leftFour_mem_rightFourSet_iff fill hfill u Y)

private def fillFourThree (y₀ _ : Fin 4) : Fin 9 := ⟨2 * y₀.1 + 2, by omega⟩

private def fillFourFour (_ y₁ : Fin 4) : Fin 9 := ⟨2 * y₁.1 + 2, by omega⟩

private def fillFourFive (y₀ _ : Fin 4) : Fin 9 := ⟨2 * y₀.1, by omega⟩

/-- Explicit induced embedding $B_{4, 2} \hookrightarrow_g B_{9, 3}$ realizing left vertices
`2, 4, 6, 8` (zero-indexed `1, 3, 5, 7`) and right-vertex triples with middle gap elements
`{1, 2, 3}`, `{1, 2, 5}`, `{1, 2, 7}`, `{3, 4, 5}`, `{3, 4, 7}`, `{5, 6, 7}`. -/
def figFourThreeEmbedding : subsetIncidenceGraph 4 2 ↪g subsetIncidenceGraph 9 3 :=
  figFourEmbeddingOfFill fillFourThree (fun y₀ _ ↦ by change (2 * y₀.1 + 2) % 2 = 0; omega)

/-- Explicit induced embedding $B_{4, 2} \hookrightarrow_g B_{9, 3}$ realizing left vertices
`2, 4, 6, 8` (zero-indexed `1, 3, 5, 7`) and right-vertex triples with largest gap elements
`{1, 3, 4}`, `{1, 5, 6}`, `{1, 7, 8}`, `{3, 5, 6}`, `{3, 7, 8}`, `{5, 7, 8}`. -/
def figFourFourEmbedding : subsetIncidenceGraph 4 2 ↪g subsetIncidenceGraph 9 3 :=
  figFourEmbeddingOfFill fillFourFour (fun _ y₁ ↦ by change (2 * y₁.1 + 2) % 2 = 0; omega)

/-- Explicit induced embedding $B_{4, 2} \hookrightarrow_g B_{9, 3}$ realizing left vertices
`2, 4, 6, 8` (zero-indexed `1, 3, 5, 7`) and right-vertex triples with smallest gap elements
`{0, 1, 3}`, `{0, 1, 5}`, `{0, 1, 7}`, `{2, 3, 5}`, `{2, 3, 7}`, `{4, 5, 7}`. -/
def figFourFiveEmbedding : subsetIncidenceGraph 4 2 ↪g subsetIncidenceGraph 9 3 :=
  figFourEmbeddingOfFill fillFourFive (fun y₀ _ ↦ by change (2 * y₀.1) % 2 = 0; omega)

@[simp]
theorem figFourThreeEmbedding_apply_inl (u : Fin 4) :
    figFourThreeEmbedding (.inl u) = .inl ⟨2 * u.1 + 1, by omega⟩ := by rfl

@[simp]
theorem figFourFourEmbedding_apply_inl (u : Fin 4) :
    figFourFourEmbedding (.inl u) = .inl ⟨2 * u.1 + 1, by omega⟩ := by rfl

@[simp]
theorem figFourFiveEmbedding_apply_inl (u : Fin 4) :
    figFourFiveEmbedding (.inl u) = .inl ⟨2 * u.1 + 1, by omega⟩ := by rfl

private lemma figFourEmbeddingOfFill_inr_eq (fill : Fin 4 → Fin 4 → Fin 9)
    (hfill : ∀ y₀ y₁, (fill y₀ y₁).1 % 2 = 0) {a b : Fin 4} (hab : a < b)
    (Y : SubsetVertex 4 2) (hY : Y.1 = {a, b}) (S : Finset (Fin 9))
    (hS : ({leftFour a, leftFour b, fill a b} : Finset (Fin 9)) = S) :
    ∃ hcard, figFourEmbeddingOfFill fill hfill (.inr Y) = .inr ⟨S, hcard⟩ := by
  obtain ⟨h0, h1⟩ := orderEmbOfFin_pair_eq hab Y hY
  have hset : rightFourSet fill Y = S := by
    rw [← hS]
    change ({leftFour (Y.1.orderEmbOfFin Y.2 0), leftFour (Y.1.orderEmbOfFin Y.2 1),
      fill (Y.1.orderEmbOfFin Y.2 0) (Y.1.orderEmbOfFin Y.2 1)} : Finset (Fin 9)) = _
    rw [h0, h1]
  refine ⟨hset ▸ rightFourSet_card fill hfill Y, ?_⟩
  exact congrArg (Sum.inr : SubsetVertex 9 3 → Fin 9 ⊕ SubsetVertex 9 3) (Subtype.ext hset)

/-- Exact right-vertex image table of `figFourThreeEmbedding` on the six two-element subsets of
`Fin 4`. -/
theorem figFourThreeEmbedding_inr_table (Y : SubsetVertex 4 2) :
    (Y.1 = {0, 1} → ∃ h, figFourThreeEmbedding (.inr Y) = .inr ⟨{1, 2, 3}, h⟩) ∧
    (Y.1 = {0, 2} → ∃ h, figFourThreeEmbedding (.inr Y) = .inr ⟨{1, 2, 5}, h⟩) ∧
    (Y.1 = {0, 3} → ∃ h, figFourThreeEmbedding (.inr Y) = .inr ⟨{1, 2, 7}, h⟩) ∧
    (Y.1 = {1, 2} → ∃ h, figFourThreeEmbedding (.inr Y) = .inr ⟨{3, 4, 5}, h⟩) ∧
    (Y.1 = {1, 3} → ∃ h, figFourThreeEmbedding (.inr Y) = .inr ⟨{3, 4, 7}, h⟩) ∧
    (Y.1 = {2, 3} → ∃ h, figFourThreeEmbedding (.inr Y) = .inr ⟨{5, 6, 7}, h⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun hY ↦ figFourEmbeddingOfFill_inr_eq fillFourThree _
      (by decide : (0 : Fin 4) < 1) Y hY {1, 2, 3} (by decide)
  · exact fun hY ↦ figFourEmbeddingOfFill_inr_eq fillFourThree _
      (by decide : (0 : Fin 4) < 2) Y hY {1, 2, 5} (by decide)
  · exact fun hY ↦ figFourEmbeddingOfFill_inr_eq fillFourThree _
      (by decide : (0 : Fin 4) < 3) Y hY {1, 2, 7} (by decide)
  · exact fun hY ↦ figFourEmbeddingOfFill_inr_eq fillFourThree _
      (by decide : (1 : Fin 4) < 2) Y hY {3, 4, 5} (by decide)
  · exact fun hY ↦ figFourEmbeddingOfFill_inr_eq fillFourThree _
      (by decide : (1 : Fin 4) < 3) Y hY {3, 4, 7} (by decide)
  · exact fun hY ↦ figFourEmbeddingOfFill_inr_eq fillFourThree _
      (by decide : (2 : Fin 4) < 3) Y hY {5, 6, 7} (by decide)

/-- Exact right-vertex image table of `figFourFourEmbedding` on the six two-element subsets of
`Fin 4`. -/
theorem figFourFourEmbedding_inr_table (Y : SubsetVertex 4 2) :
    (Y.1 = {0, 1} → ∃ h, figFourFourEmbedding (.inr Y) = .inr ⟨{1, 3, 4}, h⟩) ∧
    (Y.1 = {0, 2} → ∃ h, figFourFourEmbedding (.inr Y) = .inr ⟨{1, 5, 6}, h⟩) ∧
    (Y.1 = {0, 3} → ∃ h, figFourFourEmbedding (.inr Y) = .inr ⟨{1, 7, 8}, h⟩) ∧
    (Y.1 = {1, 2} → ∃ h, figFourFourEmbedding (.inr Y) = .inr ⟨{3, 5, 6}, h⟩) ∧
    (Y.1 = {1, 3} → ∃ h, figFourFourEmbedding (.inr Y) = .inr ⟨{3, 7, 8}, h⟩) ∧
    (Y.1 = {2, 3} → ∃ h, figFourFourEmbedding (.inr Y) = .inr ⟨{5, 7, 8}, h⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun hY ↦ figFourEmbeddingOfFill_inr_eq fillFourFour _
      (by decide : (0 : Fin 4) < 1) Y hY {1, 3, 4} (by decide)
  · exact fun hY ↦ figFourEmbeddingOfFill_inr_eq fillFourFour _
      (by decide : (0 : Fin 4) < 2) Y hY {1, 5, 6} (by decide)
  · exact fun hY ↦ figFourEmbeddingOfFill_inr_eq fillFourFour _
      (by decide : (0 : Fin 4) < 3) Y hY {1, 7, 8} (by decide)
  · exact fun hY ↦ figFourEmbeddingOfFill_inr_eq fillFourFour _
      (by decide : (1 : Fin 4) < 2) Y hY {3, 5, 6} (by decide)
  · exact fun hY ↦ figFourEmbeddingOfFill_inr_eq fillFourFour _
      (by decide : (1 : Fin 4) < 3) Y hY {3, 7, 8} (by decide)
  · exact fun hY ↦ figFourEmbeddingOfFill_inr_eq fillFourFour _
      (by decide : (2 : Fin 4) < 3) Y hY {5, 7, 8} (by decide)

/-- Exact right-vertex image table of `figFourFiveEmbedding` on the six two-element subsets of
`Fin 4`. -/
theorem figFourFiveEmbedding_inr_table (Y : SubsetVertex 4 2) :
    (Y.1 = {0, 1} → ∃ h, figFourFiveEmbedding (.inr Y) = .inr ⟨{0, 1, 3}, h⟩) ∧
    (Y.1 = {0, 2} → ∃ h, figFourFiveEmbedding (.inr Y) = .inr ⟨{0, 1, 5}, h⟩) ∧
    (Y.1 = {0, 3} → ∃ h, figFourFiveEmbedding (.inr Y) = .inr ⟨{0, 1, 7}, h⟩) ∧
    (Y.1 = {1, 2} → ∃ h, figFourFiveEmbedding (.inr Y) = .inr ⟨{2, 3, 5}, h⟩) ∧
    (Y.1 = {1, 3} → ∃ h, figFourFiveEmbedding (.inr Y) = .inr ⟨{2, 3, 7}, h⟩) ∧
    (Y.1 = {2, 3} → ∃ h, figFourFiveEmbedding (.inr Y) = .inr ⟨{4, 5, 7}, h⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun hY ↦ figFourEmbeddingOfFill_inr_eq fillFourFive _
      (by decide : (0 : Fin 4) < 1) Y hY {0, 1, 3} (by decide)
  · exact fun hY ↦ figFourEmbeddingOfFill_inr_eq fillFourFive _
      (by decide : (0 : Fin 4) < 2) Y hY {0, 1, 5} (by decide)
  · exact fun hY ↦ figFourEmbeddingOfFill_inr_eq fillFourFive _
      (by decide : (0 : Fin 4) < 3) Y hY {0, 1, 7} (by decide)
  · exact fun hY ↦ figFourEmbeddingOfFill_inr_eq fillFourFive _
      (by decide : (1 : Fin 4) < 2) Y hY {2, 3, 5} (by decide)
  · exact fun hY ↦ figFourEmbeddingOfFill_inr_eq fillFourFive _
      (by decide : (1 : Fin 4) < 3) Y hY {2, 3, 7} (by decide)
  · exact fun hY ↦ figFourEmbeddingOfFill_inr_eq fillFourFive _
      (by decide : (2 : Fin 4) < 3) Y hY {4, 5, 7} (by decide)

private def vecThree {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | 2 => c

private lemma hasInducedMonoCopy_subsetIncidenceGraph_of_inl_inr {W κ : Type*}
    {H : SimpleGraph W} {a b : ℕ} {col : H.EdgeLabeling κ} {c : κ}
    (f : subsetIncidenceGraph a b ↪g H)
    (hcross : ∀ (u : Fin a) (Y : SubsetVertex a b) (hu : u ∈ Y.1),
      col.get (f (.inl u)) (f (.inr Y))
        (f.map_adj_iff.mpr (subsetIncidenceGraph_adj_inl_inr.mpr hu)) = c) :
    HasInducedMonoCopy H (subsetIncidenceGraph a b) col c := by
  refine HasInducedMonoCopy.of_forall_adj f ?_
  rintro (u | Y) (u' | Y') hadj
  · exact absurd hadj not_subsetIncidenceGraph_adj_inl_inl
  · exact hcross u Y' (subsetIncidenceGraph_adj_inl_inr.mp hadj)
  · rw [SimpleGraph.EdgeLabeling.get_comm]
    exact hcross u' Y (subsetIncidenceGraph_adj_inr_inl.mp hadj)
  · exact absurd hadj not_subsetIncidenceGraph_adj_inr_inr

private lemma strictMono_vecThree {α : Type*} [Preorder α] {a b c : α}
    (hab : a < b) (hbc : b < c) : StrictMono (vecThree a b c) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [vecThree, hab.trans hbc]

private lemma orderEmbOfFin_rightFourSet_eq (fill : Fin 4 → Fin 4 → Fin 9)
    (Y : SubsetVertex 4 2) (hcard : (rightFourSet fill Y).card = 3) (a b c : Fin 9)
    (hab : a.1 < b.1) (hbc : b.1 < c.1)
    (ha : a ∈ rightFourSet fill Y) (hb : b ∈ rightFourSet fill Y)
    (hc : c ∈ rightFourSet fill Y) :
    let X : SubsetVertex 9 3 := ⟨rightFourSet fill Y, hcard⟩
    X.1.orderEmbOfFin X.2 0 = a ∧ X.1.orderEmbOfFin X.2 1 = b ∧
      X.1.orderEmbOfFin X.2 2 = c := by
  have hmono : StrictMono (vecThree a b c) :=
    strictMono_vecThree (Fin.lt_def.mpr hab) (Fin.lt_def.mpr hbc)
  have hmem : ∀ i, vecThree a b c i ∈ rightFourSet fill Y := fun i ↦ by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have heq := Finset.orderEmbOfFin_unique (s := rightFourSet fill Y) hcard hmem hmono
  exact ⟨by simpa [vecThree] using congrFun heq.symm 0,
    by simpa [vecThree] using congrFun heq.symm 1,
    by simpa [vecThree] using congrFun heq.symm 2⟩

private lemma hasInducedMonoCopy_of_figFour_aux (fill : Fin 4 → Fin 4 → Fin 9)
    (hfill : ∀ y₀ y₁, (fill y₀ y₁).1 % 2 = 0)
    (col : (subsetIncidenceGraph 9 3).EdgeLabeling (Fin 2)) (c : Fin 2)
    (i₀ j₀ : Fin 3)
    (hspec : ∀ (X : SubsetVertex 9 3) (t : Fin 3), t = i₀ ∨ t = j₀ →
      col.get (.inl (X.1.orderEmbOfFin X.2 t)) (.inr X)
        (subsetIncidenceGraph_adj_inl_inr.mpr (X.1.orderEmbOfFin_mem X.2 t)) = c)
    (hord : ∀ (Y : SubsetVertex 4 2) (hcard : (rightFourSet fill Y).card = 3),
      let eY := Y.1.orderEmbOfFin Y.2
      let X : SubsetVertex 9 3 := ⟨rightFourSet fill Y, hcard⟩
      X.1.orderEmbOfFin X.2 i₀ = leftFour (eY 0) ∧
        X.1.orderEmbOfFin X.2 j₀ = leftFour (eY 1)) :
    HasInducedMonoCopy (subsetIncidenceGraph 9 3) (subsetIncidenceGraph 4 2) col c := by
  let emb := figFourEmbeddingOfFill fill hfill
  refine hasInducedMonoCopy_subsetIncidenceGraph_of_inl_inr emb fun u Y hadj ↦ ?_
  let hcard := rightFourSet_card fill hfill Y
  let X : SubsetVertex 9 3 := ⟨rightFourSet fill Y, hcard⟩
  obtain ⟨hi, hj⟩ := hord Y hcard
  rcases (mem_iff_eq_orderEmbOfFin_two Y u).mp hadj with rfl | rfl
  · have h0 := hspec X i₀ (Or.inl rfl)
    convert h0 using 2
    · exact congrArg Sum.inl hi.symm
    · rfl
  · have h1 := hspec X j₀ (Or.inr rfl)
    convert h1 using 2
    · exact congrArg Sum.inl hj.symm
    · rfl

/-- Monochromaticity of `figFourThreeEmbedding` under the `{0, 2}` homogeneity hypothesis on
`subsetIncidenceGraph 9 3`. -/
theorem hasInducedMonoCopy_of_figFourThree
    (col : (subsetIncidenceGraph 9 3).EdgeLabeling (Fin 2)) (c : Fin 2)
    (hspec : ∀ (X : SubsetVertex 9 3) (t : Fin 3), t ∈ ({0, 2} : Finset (Fin 3)) →
      col.get (.inl (X.1.orderEmbOfFin X.2 t)) (.inr X)
        (subsetIncidenceGraph_adj_inl_inr.mpr (X.1.orderEmbOfFin_mem X.2 t)) = c) :
    HasInducedMonoCopy (subsetIncidenceGraph 9 3) (subsetIncidenceGraph 4 2) col c := by
  refine hasInducedMonoCopy_of_figFour_aux fillFourThree
    (fun y₀ _ ↦ by change (2 * y₀.1 + 2) % 2 = 0; omega) col c 0 2
    (fun X t ht ↦ hspec X t (by simp [ht])) ?_
  intro Y hcard
  let eY := Y.1.orderEmbOfFin Y.2
  have hlt : (eY 0).1 < (eY 1).1 := Fin.lt_def.mp (eY.strictMono (by decide : (0 : Fin 2) < 1))
  obtain ⟨h0, -, h2⟩ := orderEmbOfFin_rightFourSet_eq fillFourThree Y hcard
    (leftFour (eY 0)) (fillFourThree (eY 0) (eY 1)) (leftFour (eY 1))
    (by change 2 * (eY 0).1 + 1 < 2 * (eY 0).1 + 2; omega)
    (by change 2 * (eY 0).1 + 2 < 2 * (eY 1).1 + 1; omega)
    (by dsimp [eY]; simp [rightFourSet])
    (by dsimp [eY]; simp [rightFourSet])
    (by dsimp [eY]; simp [rightFourSet])
  exact ⟨h0, h2⟩

/-- Monochromaticity of `figFourFourEmbedding` under the `{0, 1}` homogeneity hypothesis on
`subsetIncidenceGraph 9 3`. -/
theorem hasInducedMonoCopy_of_figFourFour
    (col : (subsetIncidenceGraph 9 3).EdgeLabeling (Fin 2)) (c : Fin 2)
    (hspec : ∀ (X : SubsetVertex 9 3) (t : Fin 3), t ∈ ({0, 1} : Finset (Fin 3)) →
      col.get (.inl (X.1.orderEmbOfFin X.2 t)) (.inr X)
        (subsetIncidenceGraph_adj_inl_inr.mpr (X.1.orderEmbOfFin_mem X.2 t)) = c) :
    HasInducedMonoCopy (subsetIncidenceGraph 9 3) (subsetIncidenceGraph 4 2) col c := by
  refine hasInducedMonoCopy_of_figFour_aux fillFourFour
    (fun _ y₁ ↦ by change (2 * y₁.1 + 2) % 2 = 0; omega) col c 0 1
    (fun X t ht ↦ hspec X t (by simp [ht])) ?_
  intro Y hcard
  let eY := Y.1.orderEmbOfFin Y.2
  have hlt : (eY 0).1 < (eY 1).1 := Fin.lt_def.mp (eY.strictMono (by decide : (0 : Fin 2) < 1))
  obtain ⟨h0, h1, -⟩ := orderEmbOfFin_rightFourSet_eq fillFourFour Y hcard
    (leftFour (eY 0)) (leftFour (eY 1)) (fillFourFour (eY 0) (eY 1))
    (by change 2 * (eY 0).1 + 1 < 2 * (eY 1).1 + 1; omega)
    (by change 2 * (eY 1).1 + 1 < 2 * (eY 1).1 + 2; omega)
    (by dsimp [eY]; simp [rightFourSet])
    (by dsimp [eY]; simp [rightFourSet])
    (by dsimp [eY]; simp [rightFourSet])
  exact ⟨h0, h1⟩

/-- Monochromaticity of `figFourFiveEmbedding` under the `{1, 2}` homogeneity hypothesis on
`subsetIncidenceGraph 9 3`. -/
theorem hasInducedMonoCopy_of_figFourFive
    (col : (subsetIncidenceGraph 9 3).EdgeLabeling (Fin 2)) (c : Fin 2)
    (hspec : ∀ (X : SubsetVertex 9 3) (t : Fin 3), t ∈ ({1, 2} : Finset (Fin 3)) →
      col.get (.inl (X.1.orderEmbOfFin X.2 t)) (.inr X)
        (subsetIncidenceGraph_adj_inl_inr.mpr (X.1.orderEmbOfFin_mem X.2 t)) = c) :
    HasInducedMonoCopy (subsetIncidenceGraph 9 3) (subsetIncidenceGraph 4 2) col c := by
  refine hasInducedMonoCopy_of_figFour_aux fillFourFive
    (fun y₀ _ ↦ by change (2 * y₀.1) % 2 = 0; omega) col c 1 2
    (fun X t ht ↦ hspec X t (by simp [ht])) ?_
  intro Y hcard
  let eY := Y.1.orderEmbOfFin Y.2
  have hlt : (eY 0).1 < (eY 1).1 := Fin.lt_def.mp (eY.strictMono (by decide : (0 : Fin 2) < 1))
  obtain ⟨-, h1, h2⟩ := orderEmbOfFin_rightFourSet_eq fillFourFive Y hcard
    (fillFourFive (eY 0) (eY 1)) (leftFour (eY 0)) (leftFour (eY 1))
    (by change 2 * (eY 0).1 < 2 * (eY 0).1 + 1; omega)
    (by change 2 * (eY 0).1 + 1 < 2 * (eY 1).1 + 1; omega)
    (by dsimp [eY]; simp [rightFourSet])
    (by dsimp [eY]; simp [rightFourSet])
    (by dsimp [eY]; simp [rightFourSet])
  exact ⟨h1, h2⟩

private lemma exists_subset_mono_color_two_mul_sub_one {b : ℕ} (hb : 1 ≤ b)
    (f : Fin (2 * b - 1) → Fin 2) :
    ∃ (c : Fin 2) (I : SubsetVertex (2 * b - 1) b), ∀ t ∈ I.1, f t = c := by
  let S₀ := Finset.univ.filter (fun t : Fin (2 * b - 1) ↦ f t = 0)
  let S₁ := Finset.univ.filter (fun t : Fin (2 * b - 1) ↦ f t = 1)
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro t ht0 ht1
    simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at ht0 ht1
    rw [ht0] at ht1
    exact absurd ht1 (by decide)
  have hunion : S₀ ∪ S₁ = Finset.univ := by
    ext t
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h0 : f t = 0
    · exact Or.inl h0
    · refine Or.inr (Fin.ext ?_)
      have hlt : (f t).1 < 2 := (f t).isLt
      have hne : (f t).1 ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
      omega
  have hsum : S₀.card + S₁.card = 2 * b - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  by_cases h0 : b ≤ S₀.card
  · obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq h0
    refine ⟨0, ⟨I, hIcard⟩, fun t ht ↦ ?_⟩
    exact (Finset.mem_filter.mp (hIsub ht)).2
  · have h1 : b ≤ S₁.card := by omega
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq h1
    refine ⟨1, ⟨I, hIcard⟩, fun t ht ↦ ?_⟩
    exact (Finset.mem_filter.mp (hIsub ht)).2

private lemma subsetVertex_three_two_cases (I : SubsetVertex 3 2) :
    I.1 = {0, 2} ∨ I.1 = {0, 1} ∨ I.1 = {1, 2} := by
  have hc : I.1.card = 2 := I.2
  obtain ⟨a, b, hab, hI⟩ := Finset.card_eq_two.mp hc
  rw [hI]
  fin_cases a <;> fin_cases b
  all_goals simp at hab
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (Finset.pair_comm _ _))
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl (Finset.pair_comm _ _)
  · exact Or.inr (Or.inr (Finset.pair_comm _ _))

/-- Explicit induced Ramsey theorem for $B_{4, 2}$ inside $B_{R_{3, 6}(9), 3}$: every
$2$-coloring of $B_{R_{3, 6}(9), 3}$ admits an induced monochromatic copy of $B_{4, 2}$. -/
theorem induced_subsetIncidenceGraph_four_two_explicit
    (col : (subsetIncidenceGraph (hypergraphRamseyNumber 3 6 9) 3).EdgeLabeling (Fin 2)) :
    ∃ c : Fin 2, HasInducedMonoCopy
      (subsetIncidenceGraph (hypergraphRamseyNumber 3 6 9) 3) (subsetIncidenceGraph 4 2) col c := by
  classical
  let n := hypergraphRamseyNumber 3 6 9
  have hchoice : ∀ X : SubsetVertex n 3, ∃ p : Fin 2 × SubsetVertex 3 2,
      ∀ t ∈ p.2.1, col.get (.inl (X.1.orderEmbOfFin X.2 t)) (.inr X)
        (subsetIncidenceGraph_adj_inl_inr.mpr (X.1.orderEmbOfFin_mem X.2 t)) = p.1 := by
    intro X
    obtain ⟨c, I, hI⟩ := exists_subset_mono_color_two_mul_sub_one (b := 2) (by decide)
      (fun t ↦ col.get (.inl (X.1.orderEmbOfFin X.2 t)) (.inr X)
        (subsetIncidenceGraph_adj_inl_inr.mpr (X.1.orderEmbOfFin_mem X.2 t)))
    exact ⟨(c, I), hI⟩
  have hcardCode : Fintype.card (Fin 2 × SubsetVertex 3 2) = 6 := by
    rw [Fintype.card_prod, Fintype.card_fin, card_subsetVertex]
    decide
  let eCode : Fin 2 × SubsetVertex 3 2 ≃ Fin 6 := Fintype.equivFinOfCardEq hcardCode
  let col' : {e : Finset (Fin n) // e.card = 3} → Fin 6 :=
    fun X ↦ eCode (Classical.choose (hchoice X))
  obtain ⟨H, hHcard, hHhom⟩ := hypergraphRamseyNumber_spec 3 6 9 col'
  obtain ⟨X₀, hX₀sub, hX₀card⟩ := Finset.exists_subset_card_eq (s := H) (n := 3) (by omega)
  let p₀ := Classical.choose (hchoice ⟨X₀, hX₀card⟩)
  let c₀ := p₀.1
  let I₀ := p₀.2
  have hconst : ∀ (X : SubsetVertex n 3), X.1 ⊆ H →
      ∀ t ∈ I₀.1, col.get (.inl (X.1.orderEmbOfFin X.2 t)) (.inr X)
        (subsetIncidenceGraph_adj_inl_inr.mpr (X.1.orderEmbOfFin_mem X.2 t)) = c₀ := by
    intro X hXH t ht
    have heq : Classical.choose (hchoice X) = p₀ :=
      eCode.injective (hHhom X ⟨X₀, hX₀card⟩ hXH hX₀sub)
    have hspec := Classical.choose_spec (hchoice X)
    rw [heq] at hspec
    exact hspec t ht
  let h : Fin 9 ↪o Fin n := H.orderEmbOfFin hHcard
  let embH : subsetIncidenceGraph 9 3 ↪g subsetIncidenceGraph n 3 :=
    embeddingSubsetIncidenceOfLeft h.toEmbedding 3
  let col₉ : (subsetIncidenceGraph 9 3).EdgeLabeling (Fin 2) := col.pullback embH.toHom
  have hspec₉ : ∀ (X : SubsetVertex 9 3) (t : Fin 3), t ∈ I₀.1 →
      col₉.get (.inl (X.1.orderEmbOfFin X.2 t)) (.inr X)
        (subsetIncidenceGraph_adj_inl_inr.mpr (X.1.orderEmbOfFin_mem X.2 t)) = c₀ := by
    intro X t ht
    let Xn : SubsetVertex n 3 := ⟨X.1.map h.toEmbedding, by simp [X.2]⟩
    have hXnSub : Xn.1 ⊆ H := by
      intro y hy
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hy
      exact H.orderEmbOfFin_mem hHcard z
    have hord : (X.1.orderEmbOfFin X.2).trans h = Xn.1.orderEmbOfFin Xn.2 := by
      refine Finset.orderEmbOfFin_unique' Xn.2 (fun i ↦ ?_)
      simp [Xn, X.1.orderEmbOfFin_mem X.2 i]
    have hval := hconst Xn hXnSub t ht
    have hpt : (Xn.1.orderEmbOfFin Xn.2) t = h ((X.1.orderEmbOfFin X.2) t) := by
      rw [← hord]
      rfl
    have hget : col₉.get (.inl (X.1.orderEmbOfFin X.2 t)) (.inr X)
        (subsetIncidenceGraph_adj_inl_inr.mpr (X.1.orderEmbOfFin_mem X.2 t)) =
        col.get (.inl (Xn.1.orderEmbOfFin Xn.2 t)) (.inr Xn)
          (subsetIncidenceGraph_adj_inl_inr.mpr (Xn.1.orderEmbOfFin_mem Xn.2 t)) := by
      have hed : embH.toHom.mapEdgeSet
          ⟨s(.inl (X.1.orderEmbOfFin X.2 t), .inr X),
            subsetIncidenceGraph_adj_inl_inr.mpr (X.1.orderEmbOfFin_mem X.2 t)⟩ =
          ⟨s(.inl (Xn.1.orderEmbOfFin Xn.2 t), .inr Xn),
            subsetIncidenceGraph_adj_inl_inr.mpr (Xn.1.orderEmbOfFin_mem Xn.2 t)⟩ := by
        ext
        simp [embH, Xn, hpt]
      exact congrArg col hed
    exact hget.trans hval
  refine ⟨c₀, HasInducedMonoCopy.of_embedding_host embH ?_⟩
  rcases subsetVertex_three_two_cases I₀ with hI | hI | hI
  · exact hasInducedMonoCopy_of_figFourThree col₉ c₀ (fun X t ht ↦ hspec₉ X t (hI ▸ ht))
  · exact hasInducedMonoCopy_of_figFourFour col₉ c₀ (fun X t ht ↦ hspec₉ X t (hI ▸ ht))
  · exact hasInducedMonoCopy_of_figFourFive col₉ c₀ (fun X t ht ↦ hspec₉ X t (hI ▸ ht))

/-- Existence of $n, k \in \mathbb{N}$ such that every $2$-coloring of $B_{n, k}$ admits an
induced monochromatic copy of $B_{4, 2}$. -/
theorem exists_induced_subsetIncidenceGraph_four_two :
    ∃ n k : ℕ, ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy (subsetIncidenceGraph n k) (subsetIncidenceGraph 4 2) col c :=
  ⟨hypergraphRamseyNumber 3 6 9, 3, induced_subsetIncidenceGraph_four_two_explicit⟩

end RestrictionAndFourTwo

/-! ### 3. General Induced $B_{a, b}$ Ramsey Theorem -/

section GeneralInducedSubsetRamsey

private def leftGapVertex {a b : ℕ} (hb : 1 ≤ b) (u : Fin a) : Fin (a * b + b - 1) :=
  ⟨u.1 * b + (b - 1), by
    have hu : u.1 + 1 ≤ a := u.isLt
    have hmul : (u.1 + 1) * b ≤ a * b := Nat.mul_le_mul_right b hu
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

private lemma leftGapVertex_strictMono {a b : ℕ} (hb : 1 ≤ b) :
    StrictMono (leftGapVertex (a := a) hb) := by
  intro u v huv
  change u.1 * b + (b - 1) < v.1 * b + (b - 1)
  have huv1 : u.1 + 1 ≤ v.1 := huv
  have hmul : (u.1 + 1) * b ≤ v.1 * b := Nat.mul_le_mul_right b huv1
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private lemma leftGapVertex_mod {a b : ℕ} (hb : 1 ≤ b) (u : Fin a) :
    (leftGapVertex hb u).1 % b = b - 1 := by
  change (u.1 * b + (b - 1)) % b = b - 1
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private def rankIn {k b : ℕ} (I : SubsetVertex k b) (t : Fin k) : ℕ :=
  #(I.1.filter (· < t))

private def rankOut {k b : ℕ} (I : SubsetVertex k b) (t : Fin k) : ℕ :=
  #((Finset.univ \ I.1).filter (· < t))

private lemma rankIn_le {k b : ℕ} (I : SubsetVertex k b) (t : Fin k) : rankIn I t ≤ b := by
  simpa [rankIn, I.2] using Finset.card_le_card (Finset.filter_subset _ I.1)

private lemma rankIn_lt_of_mem {k b : ℕ} (I : SubsetVertex k b) {t : Fin k} (ht : t ∈ I.1) :
    rankIn I t < b := by
  have hlt : (I.1.filter (· < t)).card < I.1.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ I.1, fun heq ↦ by
        have hmem : t ∈ I.1.filter (· < t) := heq.symm ▸ ht
        exact lt_irrefl t (Finset.mem_filter.mp hmem).2⟩)
  change (I.1.filter (· < t)).card < b
  have hI := I.2
  omega

private lemma rankOut_lt_of_notMem {b : ℕ} (hb : 1 ≤ b) (I : SubsetVertex (2 * b - 1) b)
    {t : Fin (2 * b - 1)} (ht : t ∉ I.1) :
    rankOut I t < b - 1 := by
  have hcompl : (Finset.univ \ I.1).card = b - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, I.2]
    omega
  have hlt : ((Finset.univ \ I.1).filter (· < t)).card < (Finset.univ \ I.1).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq ↦ by
        have hmem : t ∈ (Finset.univ \ I.1).filter (· < t) :=
          heq.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩
        exact lt_irrefl t (Finset.mem_filter.mp hmem).2⟩)
  change ((Finset.univ \ I.1).filter (· < t)).card < b - 1
  omega

private lemma rankIn_mono {k b : ℕ} (I : SubsetVertex k b) {t₁ t₂ : Fin k} (h : t₁ ≤ t₂) :
    rankIn I t₁ ≤ rankIn I t₂ :=
  Finset.card_le_card fun _ hx ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hx).1, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 h⟩

private lemma rankIn_add_one_le_of_lt {k b : ℕ} (I : SubsetVertex k b) {t₁ t₂ : Fin k}
    (h : t₁ < t₂) (ht₁ : t₁ ∈ I.1) : rankIn I t₁ + 1 ≤ rankIn I t₂ := by
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fun _ hx ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hx).1, lt_trans (Finset.mem_filter.mp hx).2 h⟩,
      fun heq ↦ by
        have hmem : t₁ ∈ I.1.filter (· < t₁) :=
          heq.symm ▸ Finset.mem_filter.mpr ⟨ht₁, h⟩
        exact lt_irrefl t₁ (Finset.mem_filter.mp hmem).2⟩)

private lemma rankOut_add_one_le_of_lt {k b : ℕ} (I : SubsetVertex k b) {t₁ t₂ : Fin k}
    (h : t₁ < t₂) (ht₁ : t₁ ∉ I.1) : rankOut I t₁ + 1 ≤ rankOut I t₂ := by
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fun _ hx ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hx).1, lt_trans (Finset.mem_filter.mp hx).2 h⟩,
      fun heq ↦ by
        have hmem : t₁ ∈ (Finset.univ \ I.1).filter (· < t₁) :=
          heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ t₁, ht₁⟩, h⟩
        exact lt_irrefl t₁ (Finset.mem_filter.mp hmem).2⟩)

private lemma rankIn_orderEmbOfFin {k b : ℕ} (I : SubsetVertex k b) (j : Fin b) :
    rankIn I (I.1.orderEmbOfFin I.2 j) = j.1 := by
  let eI := I.1.orderEmbOfFin I.2
  have hbij : I.1.filter (· < eI j) =
      (Finset.univ.filter (· < j)).map eI.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hx, hxlt⟩
      have hxmap : x ∈ Finset.univ.map eI.toEmbedding := by
        rw [Finset.map_orderEmbOfFin_univ]
        exact hx
      obtain ⟨j', -, rfl⟩ := Finset.mem_map.mp hxmap
      exact ⟨j', eI.lt_iff_lt.mp hxlt, rfl⟩
    · rintro ⟨j', hj', rfl⟩
      exact ⟨I.1.orderEmbOfFin_mem I.2 j', eI.lt_iff_lt.mpr hj'⟩
  rw [rankIn, hbij, Finset.card_map, ← Finset.card_fin j.1]
  symm
  refine Finset.card_bij (fun (i : Fin j.1) _ ↦ (⟨i.1, lt_trans i.isLt j.isLt⟩ : Fin b))
    (fun i _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      exact i.isLt)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hi
  exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩

private def gapMap {a b : ℕ} (hb : 1 ≤ b) (I : SubsetVertex (2 * b - 1) b)
    (Y : SubsetVertex a b) (t : Fin (2 * b - 1)) : Fin (a * b + b - 1) :=
  let y := Y.1.orderEmbOfFin Y.2
  if ht : t ∈ I.1 then
    leftGapVertex hb (y ⟨rankIn I t, rankIn_lt_of_mem I ht⟩)
  else if hr : rankIn I t = 0 then
    ⟨rankOut I t, by
      have hq := rankOut_lt_of_notMem hb I ht
      omega⟩
  else
    ⟨((y ⟨rankIn I t - 1, by
        have hle := rankIn_le I t
        omega⟩).1 + 1) * b + rankOut I t, by
      have hq := rankOut_lt_of_notMem hb I ht
      have hlt := (y ⟨rankIn I t - 1, by have hle := rankIn_le I t; omega⟩).isLt
      have hmul : ((y ⟨rankIn I t - 1, by have hle := rankIn_le I t; omega⟩).1 + 1) * b ≤ a * b :=
        Nat.mul_le_mul_right b hlt
      omega⟩

private lemma gapMap_strictMono {a b : ℕ} (hb : 1 ≤ b) (I : SubsetVertex (2 * b - 1) b)
    (Y : SubsetVertex a b) : StrictMono (gapMap hb I Y) := by
  intro t₁ t₂ hlt
  let y := Y.1.orderEmbOfFin Y.2
  by_cases h1 : t₁ ∈ I.1 <;> by_cases h2 : t₂ ∈ I.1
  · simp only [gapMap, h1, ↓reduceDIte, h2]
    apply leftGapVertex_strictMono hb
    apply y.strictMono
    have hstep := rankIn_add_one_le_of_lt I hlt h1
    change rankIn I t₁ < rankIn I t₂
    omega
  · have hstep := rankIn_add_one_le_of_lt I hlt h1
    have hr2 : rankIn I t₂ ≠ 0 := by omega
    simp only [gapMap, h1, ↓reduceDIte, h2, hr2]
    change (leftGapVertex hb (y ⟨rankIn I t₁, rankIn_lt_of_mem I h1⟩)).1 <
      ((y ⟨rankIn I t₂ - 1, by have hle := rankIn_le I t₂; omega⟩).1 + 1) * b + rankOut I t₂
    have hy : y ⟨rankIn I t₁, rankIn_lt_of_mem I h1⟩ ≤
        y ⟨rankIn I t₂ - 1, by have hle := rankIn_le I t₂; omega⟩ :=
      y.monotone (Fin.mk_le_mk.mpr (by omega))
    have hmul : (y ⟨rankIn I t₁, rankIn_lt_of_mem I h1⟩).1 * b ≤
        (y ⟨rankIn I t₂ - 1, by have hle := rankIn_le I t₂; omega⟩).1 * b :=
      Nat.mul_le_mul_right b hy
    change _ * b + (b - 1) < _
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · have hmono := rankIn_mono I (le_of_lt hlt)
    have hq := rankOut_lt_of_notMem hb I h1
    by_cases hr1 : rankIn I t₁ = 0
    · simp only [gapMap, h1, ↓reduceDIte, hr1, h2]
      change rankOut I t₁ < (y ⟨rankIn I t₂, rankIn_lt_of_mem I h2⟩).1 * b + (b - 1)
      omega
    · simp only [gapMap, h1, ↓reduceDIte, hr1, h2]
      change ((y ⟨rankIn I t₁ - 1, by have hle := rankIn_le I t₁; omega⟩).1 + 1) * b +
          rankOut I t₁ <
        (y ⟨rankIn I t₂, rankIn_lt_of_mem I h2⟩).1 * b + (b - 1)
      have hy : (y ⟨rankIn I t₁ - 1, by have hle := rankIn_le I t₁; omega⟩).1 + 1 ≤
          (y ⟨rankIn I t₂, rankIn_lt_of_mem I h2⟩).1 :=
        y.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hmul : ((y ⟨rankIn I t₁ - 1, by have hle := rankIn_le I t₁; omega⟩).1 + 1) * b ≤
          (y ⟨rankIn I t₂, rankIn_lt_of_mem I h2⟩).1 * b :=
        Nat.mul_le_mul_right b hy
      omega
  · have hmono := rankIn_mono I (le_of_lt hlt)
    have hqstep := rankOut_add_one_le_of_lt I hlt h1
    have hq1 := rankOut_lt_of_notMem hb I h1
    by_cases hr1 : rankIn I t₁ = 0 <;> by_cases hr2 : rankIn I t₂ = 0
    · simp only [gapMap, h1, ↓reduceDIte, hr1, h2, hr2]
      change rankOut I t₁ < rankOut I t₂
      omega
    · simp only [gapMap, h1, ↓reduceDIte, hr1, h2, hr2]
      change rankOut I t₁ <
        ((y ⟨rankIn I t₂ - 1, by have hle := rankIn_le I t₂; omega⟩).1 + 1) * b + rankOut I t₂
      have hmul : 1 * b ≤ ((y ⟨rankIn I t₂ - 1, by have hle := rankIn_le I t₂; omega⟩).1 + 1) * b :=
        Nat.mul_le_mul_right b (by omega)
      rw [Nat.one_mul] at hmul
      omega
    · omega
    · simp only [gapMap, h1, ↓reduceDIte, hr1, h2, hr2]
      change ((y ⟨rankIn I t₁ - 1, by have hle := rankIn_le I t₁; omega⟩).1 + 1) * b +
          rankOut I t₁ <
        ((y ⟨rankIn I t₂ - 1, by have hle := rankIn_le I t₂; omega⟩).1 + 1) * b + rankOut I t₂
      have hle : y ⟨rankIn I t₁ - 1, by have := rankIn_le I t₁; omega⟩ ≤
          y ⟨rankIn I t₂ - 1, by have := rankIn_le I t₂; omega⟩ :=
        y.monotone (Fin.mk_le_mk.mpr (by omega))
      have hy : (y ⟨rankIn I t₁ - 1, by have := rankIn_le I t₁; omega⟩).1 + 1 ≤
          (y ⟨rankIn I t₂ - 1, by have := rankIn_le I t₂; omega⟩).1 + 1 :=
        Nat.succ_le_succ hle
      have hmul : ((y ⟨rankIn I t₁ - 1, by have := rankIn_le I t₁; omega⟩).1 + 1) * b ≤
          ((y ⟨rankIn I t₂ - 1, by have := rankIn_le I t₂; omega⟩).1 + 1) * b :=
        Nat.mul_le_mul_right b hy
      omega

private def gapOrderEmb {a b : ℕ} (hb : 1 ≤ b) (I : SubsetVertex (2 * b - 1) b)
    (Y : SubsetVertex a b) : Fin (2 * b - 1) ↪o Fin (a * b + b - 1) :=
  ⟨⟨gapMap hb I Y, (gapMap_strictMono hb I Y).injective⟩,
    (gapMap_strictMono hb I Y).le_iff_le⟩

private lemma gapOrderEmb_apply_orderEmbOfFin {a b : ℕ} (hb : 1 ≤ b)
    (I : SubsetVertex (2 * b - 1) b) (Y : SubsetVertex a b) (j : Fin b) :
    gapOrderEmb hb I Y (I.1.orderEmbOfFin I.2 j) =
      leftGapVertex hb (Y.1.orderEmbOfFin Y.2 j) := by
  have ht : I.1.orderEmbOfFin I.2 j ∈ I.1 := I.1.orderEmbOfFin_mem I.2 j
  change gapMap hb I Y (I.1.orderEmbOfFin I.2 j) = _
  simp only [gapMap, ht, ↓reduceDIte]
  congr 2
  ext
  exact rankIn_orderEmbOfFin I j

private lemma gapMap_mod_ne_of_notMem {a b : ℕ} (hb : 1 ≤ b) (I : SubsetVertex (2 * b - 1) b)
    (Y : SubsetVertex a b) {t : Fin (2 * b - 1)} (ht : t ∉ I.1) :
    (gapMap hb I Y t).1 % b ≠ b - 1 := by
  have hq := rankOut_lt_of_notMem hb I ht
  by_cases hr : rankIn I t = 0
  · simp only [gapMap, ht, ↓reduceDIte, hr]
    change rankOut I t % b ≠ b - 1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [gapMap, ht, ↓reduceDIte, hr]
    change (_ * b + rankOut I t) % b ≠ b - 1
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma leftGapVertex_mem_map_gapOrderEmb_iff {a b : ℕ} (hb : 1 ≤ b)
    (I : SubsetVertex (2 * b - 1) b) (Y : SubsetVertex a b) (u : Fin a) :
    leftGapVertex hb u ∈ Finset.univ.map (gapOrderEmb hb I Y).toEmbedding ↔ u ∈ Y.1 := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨t, -, ht⟩
    change gapOrderEmb hb I Y t = leftGapVertex hb u at ht
    by_cases htI : t ∈ I.1
    · have hgap : gapOrderEmb hb I Y t =
          leftGapVertex hb (Y.1.orderEmbOfFin Y.2 ⟨rankIn I t, rankIn_lt_of_mem I htI⟩) := by
        change gapMap hb I Y t = _
        simp [gapMap, htI]
      rw [hgap] at ht
      obtain rfl := (leftGapVertex_strictMono hb).injective ht
      exact Y.1.orderEmbOfFin_mem Y.2 _
    · exfalso
      have hmod := congrArg (fun z : Fin (a * b + b - 1) ↦ z.1 % b) ht
      rw [leftGapVertex_mod hb u] at hmod
      exact gapMap_mod_ne_of_notMem hb I Y htI hmod
  · intro hu
    have hmap : u ∈ Finset.univ.map (Y.1.orderEmbOfFin Y.2).toEmbedding := by
      rw [Finset.map_orderEmbOfFin_univ]
      exact hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hmap
    exact ⟨I.1.orderEmbOfFin I.2 j, Finset.mem_univ _,
      gapOrderEmb_apply_orderEmbOfFin hb I Y j⟩

private def generalGapEmbedding {a b n : ℕ} (hb : 1 ≤ b) (I : SubsetVertex (2 * b - 1) b)
    (h : Fin (a * b + b - 1) ↪o Fin n) :
    subsetIncidenceGraph a b ↪g subsetIncidenceGraph n (2 * b - 1) :=
  embeddingSubsetIncidenceGraph
    ⟨fun u ↦ h (leftGapVertex hb u), h.injective.comp (leftGapVertex_strictMono hb).injective⟩
    ⟨fun Y ↦ ⟨Finset.univ.map ((gapOrderEmb hb I Y).trans h).toEmbedding, by simp⟩, by
      intro Y₁ Y₂ heq
      ext u
      have hset : Finset.univ.map ((gapOrderEmb hb I Y₁).trans h).toEmbedding =
          Finset.univ.map ((gapOrderEmb hb I Y₂).trans h).toEmbedding := Subtype.ext_iff.mp heq
      have h1 : leftGapVertex hb u ∈ Finset.univ.map (gapOrderEmb hb I Y₁).toEmbedding ↔
          h (leftGapVertex hb u) ∈
            Finset.univ.map ((gapOrderEmb hb I Y₁).trans h).toEmbedding := by
        simp [Finset.mem_map, RelEmbedding.coe_trans, Function.comp_apply, h.injective.eq_iff]
      have h2 : leftGapVertex hb u ∈ Finset.univ.map (gapOrderEmb hb I Y₂).toEmbedding ↔
          h (leftGapVertex hb u) ∈
            Finset.univ.map ((gapOrderEmb hb I Y₂).trans h).toEmbedding := by
        simp [Finset.mem_map, RelEmbedding.coe_trans, Function.comp_apply, h.injective.eq_iff]
      rw [← leftGapVertex_mem_map_gapOrderEmb_iff hb I Y₁ u, h1, hset, ← h2,
        leftGapVertex_mem_map_gapOrderEmb_iff hb I Y₂ u]⟩
    (fun u Y ↦ by
      have h1 : leftGapVertex hb u ∈ Finset.univ.map (gapOrderEmb hb I Y).toEmbedding ↔
          h (leftGapVertex hb u) ∈
            Finset.univ.map ((gapOrderEmb hb I Y).trans h).toEmbedding := by
        simp [Finset.mem_map, RelEmbedding.coe_trans, Function.comp_apply, h.injective.eq_iff]
      change h (leftGapVertex hb u) ∈
          Finset.univ.map ((gapOrderEmb hb I Y).trans h).toEmbedding ↔ u ∈ Y.1
      rw [← h1, leftGapVertex_mem_map_gapOrderEmb_iff hb I Y u])

/-- Explicit induced Ramsey theorem for $B_{a, b}$ when $1 \le b \le a$: every $2$-coloring of
$B_{R_{2b - 1, 2 \binom{2b - 1}{b}}(a b + b - 1),\, 2b - 1}$ admits an induced monochromatic copy
of $B_{a, b}$. -/
theorem induced_subsetIncidenceGraph_explicit {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a)
    (col : (subsetIncidenceGraph
      (hypergraphRamseyNumber (2 * b - 1) (2 * (2 * b - 1).choose b) (a * b + b - 1))
      (2 * b - 1)).EdgeLabeling (Fin 2)) :
    ∃ c : Fin 2, HasInducedMonoCopy
      (subsetIncidenceGraph
        (hypergraphRamseyNumber (2 * b - 1) (2 * (2 * b - 1).choose b) (a * b + b - 1))
        (2 * b - 1))
      (subsetIncidenceGraph a b) col c := by
  classical
  let k := 2 * b - 1
  let cNum := 2 * (2 * b - 1).choose b
  let s := a * b + b - 1
  let n := hypergraphRamseyNumber k cNum s
  have hchoice : ∀ X : SubsetVertex n k, ∃ p : Fin 2 × SubsetVertex k b,
      ∀ t ∈ p.2.1, col.get (.inl (X.1.orderEmbOfFin X.2 t)) (.inr X)
        (subsetIncidenceGraph_adj_inl_inr.mpr (X.1.orderEmbOfFin_mem X.2 t)) = p.1 := by
    intro X
    obtain ⟨c, I, hI⟩ := exists_subset_mono_color_two_mul_sub_one hb
      (fun t ↦ col.get (.inl (X.1.orderEmbOfFin X.2 t)) (.inr X)
        (subsetIncidenceGraph_adj_inl_inr.mpr (X.1.orderEmbOfFin_mem X.2 t)))
    exact ⟨(c, I), hI⟩
  have hcardCode : Fintype.card (Fin 2 × SubsetVertex k b) = cNum := by
    rw [Fintype.card_prod, Fintype.card_fin, card_subsetVertex]
  let eCode : Fin 2 × SubsetVertex k b ≃ Fin cNum := Fintype.equivFinOfCardEq hcardCode
  let col' : {e : Finset (Fin n) // e.card = k} → Fin cNum :=
    fun X ↦ eCode (Classical.choose (hchoice X))
  obtain ⟨H, hHcard, hHhom⟩ := hypergraphRamseyNumber_spec k cNum s col'
  have hks : k ≤ s := by
    have hb2 : b ≤ b * b := Nat.le_mul_self b
    have hab : b * b ≤ a * b := Nat.mul_le_mul_right b hba
    omega
  obtain ⟨X₀, hX₀sub, hX₀card⟩ := Finset.exists_subset_card_eq (s := H) (n := k) (by omega)
  let p₀ := Classical.choose (hchoice ⟨X₀, hX₀card⟩)
  let c₀ := p₀.1
  let I₀ := p₀.2
  have hconst : ∀ (X : SubsetVertex n k), X.1 ⊆ H →
      ∀ t ∈ I₀.1, col.get (.inl (X.1.orderEmbOfFin X.2 t)) (.inr X)
        (subsetIncidenceGraph_adj_inl_inr.mpr (X.1.orderEmbOfFin_mem X.2 t)) = c₀ := by
    intro X hXH t ht
    have heq : Classical.choose (hchoice X) = p₀ :=
      eCode.injective (hHhom X ⟨X₀, hX₀card⟩ hXH hX₀sub)
    have hspec := Classical.choose_spec (hchoice X)
    rw [heq] at hspec
    exact hspec t ht
  let h : Fin s ↪o Fin n := H.orderEmbOfFin hHcard
  let emb := generalGapEmbedding hb I₀ h
  refine ⟨c₀, hasInducedMonoCopy_subsetIncidenceGraph_of_inl_inr emb fun u Y hadj ↦ ?_⟩
  let X : SubsetVertex n k :=
    ⟨Finset.univ.map ((gapOrderEmb hb I₀ Y).trans h).toEmbedding, by simp [k]⟩
  have hXsub : X.1 ⊆ H := by
    intro z hz
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hz
    exact H.orderEmbOfFin_mem hHcard _
  have hord : (gapOrderEmb hb I₀ Y).trans h = X.1.orderEmbOfFin X.2 := by
    refine Finset.orderEmbOfFin_unique' X.2 (fun t ↦ ?_)
    exact Finset.mem_map.mpr ⟨t, Finset.mem_univ t, rfl⟩
  have hu : u ∈ Finset.univ.map (Y.1.orderEmbOfFin Y.2).toEmbedding := by
    rw [Finset.map_orderEmbOfFin_univ]
    exact hadj
  obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hu
  change (Y.1.orderEmbOfFin Y.2) j = u at hj
  let t := I₀.1.orderEmbOfFin I₀.2 j
  have htmem : t ∈ I₀.1 := I₀.1.orderEmbOfFin_mem I₀.2 j
  have hpt : X.1.orderEmbOfFin X.2 t = h (leftGapVertex hb u) := by
    rw [← hord]
    change h (gapOrderEmb hb I₀ Y (I₀.1.orderEmbOfFin I₀.2 j)) = h (leftGapVertex hb u)
    rw [gapOrderEmb_apply_orderEmbOfFin, hj]
  have hval := hconst X hXsub t htmem
  convert hval using 2
  · exact congrArg Sum.inl hpt.symm
  · rfl

/-- For all $a, b \in \mathbb{N}$ with $b \le a$, there exist $n, k \in \mathbb{N}$ such that
every $2$-coloring of $B_{n, k}$ admits an induced monochromatic copy of $B_{a, b}$. -/
theorem exists_induced_subsetIncidenceGraph {a b : ℕ} (hba : b ≤ a) :
    ∃ n k : ℕ, ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy
        (subsetIncidenceGraph n k) (subsetIncidenceGraph a b) col c := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · refine ⟨a, 0, fun col ↦ ⟨0, hasInducedMonoCopy_subsetIncidenceGraph_of_inl_inr
        (SimpleGraph.Embedding.refl : subsetIncidenceGraph a 0 ↪g subsetIncidenceGraph a 0)
        fun _ X hu ↦ ?_⟩⟩
    have hX : X.1 = ∅ := Finset.card_eq_zero.mp X.2
    simp [hX] at hu
  · exact ⟨hypergraphRamseyNumber (2 * b - 1) (2 * (2 * b - 1).choose b) (a * b + b - 1),
      2 * b - 1, induced_subsetIncidenceGraph_explicit hb hba⟩

/-- Unconditional induced Ramsey theorem for all subset-incidence graphs $B_{a, b}$: for all
$a, b \in \mathbb{N}$, there exist $n, k \in \mathbb{N}$ such that every $2$-coloring of
$B_{n, k}$ admits an induced monochromatic copy of $B_{a, b}$. -/
theorem exists_induced_subsetIncidenceGraph_all (a b : ℕ) :
    ∃ n k : ℕ, ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy
        (subsetIncidenceGraph n k) (subsetIncidenceGraph a b) col c := by
  by_cases hba : b ≤ a
  · exact exists_induced_subsetIncidenceGraph hba
  · have hEmpty : IsEmpty (SubsetVertex a b) := ⟨fun X ↦ by
      have hle : X.1.card ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_le_univ X.1
      rw [X.2, Finset.card_fin] at hle
      omega⟩
    let emb : subsetIncidenceGraph a b ↪g subsetIncidenceGraph a 0 :=
      embeddingSubsetIncidenceGraph (Function.Embedding.refl _)
        ⟨fun X ↦ False.elim (hEmpty.false X), fun X ↦ False.elim (hEmpty.false X)⟩
        (fun _ X ↦ False.elim (hEmpty.false X))
    refine ⟨a, 0, fun col ↦ ⟨0, hasInducedMonoCopy_subsetIncidenceGraph_of_inl_inr emb ?_⟩⟩
    exact fun _ X _ ↦ False.elim (hEmpty.false X)

end GeneralInducedSubsetRamsey

end Papers.arxiv_2401_04922
