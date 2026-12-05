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

public import Papers.arxiv_2401_04922.BipartiteEmbedding
public import Papers.arxiv_2401_04922.InducedSubsetRamsey

/-!
# The Induced Bipartite Ramsey Theorem

This module formalizes the remaining results of Section 6 of William Gasarch and Gary Peng,
*The Induced Bipartite Ramsey Theorem: An Exposition* (`arXiv:2401.04922`), in Lean with standard
axioms. Combining the induced Ramsey theorem for subset-incidence graphs $B_{a, b}$
(`exists_induced_subsetIncidenceGraph`) with the induced embeddings of arbitrary finite bipartite
graphs into $B_{a, b}$ (`smallBipartiteEmbeddingSevenFour` and
`exists_pos_embedding_subsetIncidence_of_isBipartite`), it proves:

1. The induced bipartite Ramsey theorem for the five-edge non-complete benchmark graph $G$
   (Proposition 6.1), both existentially and with the explicit host $B_{R_{7, 70}(31), 7}$.
2. The general induced bipartite Ramsey theorem for every finite bipartite graph $G$ (Theorem 6.3),
   both for explicit bipartite graphs `fromBipartiteSet E` (with the quantitative host
   $B_{R_{2c + 1, 2 \binom{2c + 1}{c + 1}}((2c + d)(c + 1) + c),\, 2c + 1}$ when $1 \le c + d$) and
   for arbitrary finite `SimpleGraph.IsBipartite` graphs `G : SimpleGraph V`.
3. The sharp converse characterization showing that a finite simple graph admits an induced
   monochromatic copy in some $B_{n, k}$ under every $2$-coloring if and only if it is bipartite,
   together with concrete non-vacuity and sharpness benchmarks on $G$, $B_{4, 2}$, $K_{3, 3}$, and
   $K_3$.

## Main declarations

- `Papers.arxiv_2401_04922.induced_mono_smallBipartiteGraph_explicit`,
  `Papers.arxiv_2401_04922.exists_induced_mono_smallBipartiteGraph`,
  `Papers.arxiv_2401_04922.exists_induced_mono_smallBipartiteGraph_le`: quantitative and
  existential induced Ramsey theorems for the five-edge benchmark graph `smallBipartiteGraph`.
- `Papers.arxiv_2401_04922.exists_induced_mono_of_embedding_subsetIncidenceGraph`,
  `Papers.arxiv_2401_04922.exists_induced_mono_le_of_embedding_subsetIncidenceGraph`: transfer
  of the induced $B_{a, b}$ Ramsey property along any induced embedding
  $G \hookrightarrow_g B_{a, b}$ with $b \le a$.
- `Papers.arxiv_2401_04922.induced_mono_fromBipartiteSet_explicit`,
  `Papers.arxiv_2401_04922.exists_induced_mono_fromBipartiteSet`,
  `Papers.arxiv_2401_04922.exists_induced_mono_fromBipartiteSet_le`: quantitative and
  existential induced Ramsey theorems for explicit bipartite graphs `fromBipartiteSet E`.
- `Papers.arxiv_2401_04922.exists_induced_mono_of_isBipartite`,
  `Papers.arxiv_2401_04922.exists_induced_mono_of_isBipartite_le`,
  `Papers.arxiv_2401_04922.exists_induced_mono_of_isBipartiteWith`: the Induced Bipartite Ramsey
  Theorem for arbitrary finite bipartite simple graphs.
- `Papers.arxiv_2401_04922.isBipartite_of_forall_edgeLabeling_induced_mono`,
  `Papers.arxiv_2401_04922.exists_induced_mono_subsetIncidenceGraph_iff_isBipartite`,
  `Papers.arxiv_2401_04922.exists_induced_mono_subsetIncidenceGraph_le_iff_isBipartite`: sharp
  converse characterization of finite graphs satisfying the induced $B_{n, k}$ Ramsey property.
- `Papers.arxiv_2401_04922.not_exists_induced_mono_top_fin_three`,
  `Papers.arxiv_2401_04922.exists_nontrivial_induced_bipartite_ramsey_benchmarks`: non-vacuity and
  sharpness benchmarks.

## Source correspondence

Corresponds to Section 6 (`main.tex`, lines 682–758) of `arXiv:2401.04922`:
- Section 6, Proposition 6.1 (`\label{pr:simpleG}`, lines 682–697):
  `induced_mono_smallBipartiteGraph_explicit`, `exists_induced_mono_smallBipartiteGraph`,
  `exists_induced_mono_smallBipartiteGraph_le`.
- Section 6, Main Theorem (unlabelled theorem at lines 750–758):
  `exists_induced_mono_of_embedding_subsetIncidenceGraph`,
  `exists_induced_mono_le_of_embedding_subsetIncidenceGraph`,
  `induced_mono_fromBipartiteSet_explicit`, `exists_induced_mono_fromBipartiteSet`,
  `exists_induced_mono_fromBipartiteSet_le`, `exists_induced_mono_of_isBipartite`,
  `exists_induced_mono_of_isBipartite_le`, `exists_induced_mono_of_isBipartiteWith`.
- Converse characterization and non-vacuity benchmarks:
  `isBipartite_of_forall_edgeLabeling_induced_mono`,
  `exists_induced_mono_subsetIncidenceGraph_iff_isBipartite`,
  `exists_induced_mono_subsetIncidenceGraph_le_iff_isBipartite`,
  `not_exists_induced_mono_top_fin_three`, `exists_induced_mono_figTwoOneGraph`,
  `exists_induced_mono_completeBipartiteGraph`,
  `exists_nontrivial_induced_bipartite_ramsey_benchmarks`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped SimpleGraph

namespace Papers.arxiv_2401_04922

/-! ### 1. Induced Ramsey Theorem for the Benchmark Graph $G$ (Proposition 6.1) -/

section SmallBipartiteRamsey

/-- Quantitative induced Ramsey theorem for the five-edge benchmark graph `smallBipartiteGraph`:
every `Fin 2`-edge-labeling of $B_{R_{7, 2 \binom{7}{4}}(31),\, 7}$ admits an induced monochromatic
copy of `smallBipartiteGraph`. -/
theorem induced_mono_smallBipartiteGraph_explicit
    (col : (subsetIncidenceGraph
      (hypergraphRamseyNumber 7 (2 * (7 : ℕ).choose 4) 31) 7).EdgeLabeling (Fin 2)) :
    ∃ c : Fin 2, HasInducedMonoCopy
      (subsetIncidenceGraph (hypergraphRamseyNumber 7 (2 * (7 : ℕ).choose 4) 31) 7)
      smallBipartiteGraph col c := by
  obtain ⟨c, hc⟩ :=
    induced_subsetIncidenceGraph_explicit (a := 7) (b := 4) (by decide) (by decide) col
  exact ⟨c, hc.of_embedding_target smallBipartiteEmbeddingSevenFour⟩

/-- Existence of $n, k \in \mathbb{N}$ such that every $2$-coloring of $B_{n, k}$ admits an
induced monochromatic copy of `smallBipartiteGraph`. -/
theorem exists_induced_mono_smallBipartiteGraph :
    ∃ n k : ℕ, ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy (subsetIncidenceGraph n k) smallBipartiteGraph col c := by
  obtain ⟨n, k, hnk⟩ := exists_induced_subsetIncidenceGraph (a := 7) (b := 4) (by decide)
  refine ⟨n, k, fun col ↦ ?_⟩
  obtain ⟨c, hc⟩ := hnk col
  exact ⟨c, hc.of_embedding_target smallBipartiteEmbeddingSevenFour⟩

/-- Existence of $n, k \in \mathbb{N}$ with $k \le n$ such that every $2$-coloring of $B_{n, k}$
admits an induced monochromatic copy of `smallBipartiteGraph`. -/
theorem exists_induced_mono_smallBipartiteGraph_le :
    ∃ n k : ℕ, k ≤ n ∧ ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy (subsetIncidenceGraph n k) smallBipartiteGraph col c := by
  have hc : 0 < 2 * (7 : ℕ).choose 4 := by decide
  have hle : 7 ≤ hypergraphRamseyNumber 7 (2 * (7 : ℕ).choose 4) 31 :=
    le_trans (by decide : 7 ≤ 31) (le_hypergraphRamseyNumber hc)
  exact ⟨hypergraphRamseyNumber 7 (2 * (7 : ℕ).choose 4) 31, 7, hle,
    induced_mono_smallBipartiteGraph_explicit⟩

end SmallBipartiteRamsey

/-! ### 2. The General Induced Bipartite Ramsey Theorem (Theorem 6.3) -/

section GeneralInducedBipartiteRamsey

/-- Induced Ramsey theorem for `subsetIncidenceGraph a b` with $b \le a$, recording the
parameter inequality $k \le n$ on the host graph $B_{n, k}$. -/
theorem exists_induced_subsetIncidenceGraph_le {a b : ℕ} (hba : b ≤ a) :
    ∃ n k : ℕ, k ≤ n ∧ ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy
        (subsetIncidenceGraph n k) (subsetIncidenceGraph a b) col c := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · refine ⟨a, 0, Nat.zero_le a, fun col ↦ ⟨0, ?_⟩⟩
    refine HasInducedMonoCopy.of_forall_adj
      (SimpleGraph.Embedding.refl : subsetIncidenceGraph a 0 ↪g subsetIncidenceGraph a 0) ?_
    rintro (x | X) (x' | X') hadj
    · exact absurd hadj not_subsetIncidenceGraph_adj_inl_inl
    · have hX : X'.1 = ∅ := Finset.card_eq_zero.mp X'.2
      simp [hX] at hadj
    · have hX : X.1 = ∅ := Finset.card_eq_zero.mp X.2
      simp [hX] at hadj
    · exact absurd hadj not_subsetIncidenceGraph_adj_inr_inr
  · have hpos_choose : 0 < (2 * b - 1).choose b := Nat.choose_pos (by omega)
    have hc : 0 < 2 * (2 * b - 1).choose b := by omega
    have hs_le : a * b + b - 1 ≤
        hypergraphRamseyNumber (2 * b - 1) (2 * (2 * b - 1).choose b) (a * b + b - 1) :=
      le_hypergraphRamseyNumber hc
    have hb2 : b ≤ b * b := Nat.le_mul_self b
    have hab : b * b ≤ a * b := Nat.mul_le_mul_right b hba
    exact ⟨hypergraphRamseyNumber (2 * b - 1) (2 * (2 * b - 1).choose b) (a * b + b - 1),
      2 * b - 1, by omega, induced_subsetIncidenceGraph_explicit hb hba⟩

/-- Any graph `G` admitting an induced embedding `G ↪g subsetIncidenceGraph a b` with `b ≤ a`
satisfies the induced bipartite Ramsey theorem inside `subsetIncidenceGraph n k`. -/
theorem exists_induced_mono_of_embedding_subsetIncidenceGraph {V : Type*} {G : SimpleGraph V}
    {a b : ℕ} (hba : b ≤ a) (emb : G ↪g subsetIncidenceGraph a b) :
    ∃ n k : ℕ, ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy (subsetIncidenceGraph n k) G col c := by
  obtain ⟨n, k, hnk⟩ := exists_induced_subsetIncidenceGraph hba
  refine ⟨n, k, fun col ↦ ?_⟩
  obtain ⟨c, hc⟩ := hnk col
  exact ⟨c, hc.of_embedding_target emb⟩

/-- Any graph `G` admitting an induced embedding `G ↪g subsetIncidenceGraph a b` with `b ≤ a`
satisfies the induced bipartite Ramsey theorem inside `subsetIncidenceGraph n k` with `k ≤ n`. -/
theorem exists_induced_mono_le_of_embedding_subsetIncidenceGraph {V : Type*} {G : SimpleGraph V}
    {a b : ℕ} (hba : b ≤ a) (emb : G ↪g subsetIncidenceGraph a b) :
    ∃ n k : ℕ, k ≤ n ∧ ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy (subsetIncidenceGraph n k) G col c := by
  obtain ⟨n, k, hkn, hnk⟩ := exists_induced_subsetIncidenceGraph_le hba
  refine ⟨n, k, hkn, fun col ↦ ?_⟩
  obtain ⟨c, hc⟩ := hnk col
  exact ⟨c, hc.of_embedding_target emb⟩

/-- Explicit quantitative induced bipartite Ramsey theorem for any finite explicit bipartite graph
`fromBipartiteSet E` on `Fin c ⊕ Fin d` with `1 ≤ c + d`: every `Fin 2`-edge-labeling of
$B_{R_{2c + 1, 2 \binom{2c + 1}{c + 1}}((2c + d)(c + 1) + c),\, 2c + 1}$ admits an induced
monochromatic copy of `fromBipartiteSet E`. -/
theorem induced_mono_fromBipartiteSet_explicit {c d : ℕ} (hcd : 1 ≤ c + d)
    (E : Set (Fin c × Fin d))
    (col : (subsetIncidenceGraph
      (hypergraphRamseyNumber (2 * c + 1) (2 * (2 * c + 1).choose (c + 1))
        ((2 * c + d) * (c + 1) + c))
      (2 * c + 1)).EdgeLabeling (Fin 2)) :
    ∃ col₀ : Fin 2, HasInducedMonoCopy
      (subsetIncidenceGraph
        (hypergraphRamseyNumber (2 * c + 1) (2 * (2 * c + 1).choose (c + 1))
          ((2 * c + d) * (c + 1) + c))
        (2 * c + 1))
      (fromBipartiteSet E) col col₀ := by
  have hb : 1 ≤ c + 1 := Nat.succ_pos c
  have hba : c + 1 ≤ 2 * c + d := by omega
  obtain ⟨col₀, hc₀⟩ := induced_subsetIncidenceGraph_explicit hb hba col
  exact ⟨col₀, hc₀.of_embedding_target (embeddingSubsetIncidenceOfFinBipartite E)⟩

/-- Induced bipartite Ramsey theorem for any finite explicit bipartite graph `fromBipartiteSet E`:
there exist $n, k \in \mathbb{N}$ such that every $2$-coloring of $B_{n, k}$ admits an induced
monochromatic copy of `fromBipartiteSet E`. -/
theorem exists_induced_mono_fromBipartiteSet {A B : Type*} [Finite A] [Finite B]
    (E : Set (A × B)) :
    ∃ n k : ℕ, ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy (subsetIncidenceGraph n k) (fromBipartiteSet E) col c := by
  obtain ⟨a, b, _, hba, ⟨emb⟩⟩ := exists_pos_embedding_subsetIncidence_fromBipartiteSet E
  exact exists_induced_mono_of_embedding_subsetIncidenceGraph hba emb

/-- Induced bipartite Ramsey theorem for `fromBipartiteSet E` with $k \le n$. -/
theorem exists_induced_mono_fromBipartiteSet_le {A B : Type*} [Finite A] [Finite B]
    (E : Set (A × B)) :
    ∃ n k : ℕ, k ≤ n ∧ ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy (subsetIncidenceGraph n k) (fromBipartiteSet E) col c := by
  obtain ⟨a, b, _, hba, ⟨emb⟩⟩ := exists_pos_embedding_subsetIncidence_fromBipartiteSet E
  exact exists_induced_mono_le_of_embedding_subsetIncidenceGraph hba emb

/-- **The Induced Bipartite Ramsey Theorem**: for every finite bipartite simple graph `G`, there
exist $n, k \in \mathbb{N}$ such that every $2$-coloring of the edges of $B_{n, k}$ admits an
induced monochromatic copy of `G`. -/
theorem exists_induced_mono_of_isBipartite {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    ∃ n k : ℕ, ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy (subsetIncidenceGraph n k) G col c := by
  obtain ⟨a, b, _, hba, ⟨emb⟩⟩ := exists_pos_embedding_subsetIncidence_of_isBipartite hG
  exact exists_induced_mono_of_embedding_subsetIncidenceGraph hba emb

/-- **The Induced Bipartite Ramsey Theorem** (with $k \le n$): for every finite bipartite simple
graph `G`, there exist $n, k \in \mathbb{N}$ with $k \le n$ such that every $2$-coloring of the
edges of $B_{n, k}$ admits an induced monochromatic copy of `G`. -/
theorem exists_induced_mono_of_isBipartite_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    ∃ n k : ℕ, k ≤ n ∧ ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy (subsetIncidenceGraph n k) G col c := by
  obtain ⟨a, b, _, hba, ⟨emb⟩⟩ := exists_pos_embedding_subsetIncidence_of_isBipartite hG
  exact exists_induced_mono_le_of_embedding_subsetIncidenceGraph hba emb

/-- Induced bipartite Ramsey theorem stated directly for a finite simple graph `G` equipped with
an explicit bipartition `G.IsBipartiteWith A B`. -/
theorem exists_induced_mono_of_isBipartiteWith {V : Type*} [Finite V] {G : SimpleGraph V}
    {A B : Set V} (hG : G.IsBipartiteWith A B) :
    ∃ n k : ℕ, ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy (subsetIncidenceGraph n k) G col c :=
  exists_induced_mono_of_isBipartite hG.isBipartite

end GeneralInducedBipartiteRamsey

/-! ### 3. Converse Characterization, Sharpness, and Intended-Domain Benchmarks -/

section ConverseAndBenchmarks

/-- Converse direction of the induced bipartite Ramsey theorem: if some $B_{n, k}$ admits an
induced monochromatic copy of `G` under every $2$-coloring, then `G` must be bipartite. -/
theorem isBipartite_of_forall_edgeLabeling_induced_mono {V : Type*} {G : SimpleGraph V}
    (h : ∃ n k : ℕ, ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy (subsetIncidenceGraph n k) G col c) :
    G.IsBipartite := by
  obtain ⟨n, k, hnk⟩ := h
  obtain ⟨_, f, -⟩ := hnk (fun _ ↦ 0)
  exact isBipartite_of_embedding_subsetIncidenceGraph ⟨f⟩

/-- Sharp characterization of the induced bipartite Ramsey property: a finite simple graph `G`
admits an induced monochromatic copy in some $B_{n, k}$ under every $2$-coloring if and only if
`G` is bipartite. -/
theorem exists_induced_mono_subsetIncidenceGraph_iff_isBipartite {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    (∃ n k : ℕ, ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy (subsetIncidenceGraph n k) G col c) ↔
      G.IsBipartite :=
  ⟨isBipartite_of_forall_edgeLabeling_induced_mono, exists_induced_mono_of_isBipartite⟩

/-- Sharp characterization of the induced bipartite Ramsey property with $k \le n$: a finite
simple graph `G` admits an induced monochromatic copy in some $B_{n, k}$ ($k \le n$) under every
$2$-coloring if and only if `G` is bipartite. -/
theorem exists_induced_mono_subsetIncidenceGraph_le_iff_isBipartite {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    (∃ n k : ℕ, k ≤ n ∧ ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy (subsetIncidenceGraph n k) G col c) ↔
      G.IsBipartite :=
  ⟨fun ⟨n, k, _, hnk⟩ ↦ isBipartite_of_forall_edgeLabeling_induced_mono ⟨n, k, hnk⟩,
    exists_induced_mono_of_isBipartite_le⟩

/-- Sharpness witness: the non-bipartite triangle $K_3 = \top$ on `Fin 3` fails the induced
$B_{n, k}$ Ramsey property for all $n, k \in \mathbb{N}$. -/
theorem not_exists_induced_mono_top_fin_three :
    ¬ ∃ n k : ℕ, ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy (subsetIncidenceGraph n k)
        (⊤ : SimpleGraph (Fin 3)) col c :=
  fun h ↦ not_isBipartite_top_fin_three (isBipartite_of_forall_edgeLabeling_induced_mono h)

/-- Benchmark instantiation of the induced bipartite Ramsey theorem on the seven-edge bipartite
graph `figTwoOneGraph` from Figure 2.1. -/
theorem exists_induced_mono_figTwoOneGraph :
    ∃ n k : ℕ, k ≤ n ∧ ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy (subsetIncidenceGraph n k) figTwoOneGraph col c :=
  exists_induced_mono_of_isBipartite_le isBipartite_figTwoOneGraph

/-- Benchmark instantiation of the induced bipartite Ramsey theorem on complete bipartite graphs
$K_{a, b}$ inside subset-incidence hosts $B_{n, k}$. -/
theorem exists_induced_mono_completeBipartiteGraph (a b : ℕ) :
    ∃ n k : ℕ, k ≤ n ∧ ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
      ∃ c : Fin 2, HasInducedMonoCopy (subsetIncidenceGraph n k)
        (completeBipartiteGraph (Fin a) (Fin b)) col c := by
  rw [← fromBipartiteSet_univ]
  exact exists_induced_mono_fromBipartiteSet_le (@Set.univ (Fin a × Fin b))

/-- Joint intended-domain non-vacuity and sharpness bundle verifying simultaneously that:
1. `smallBipartiteGraph` is bipartite, has `5` edges, admits no induced embedding into
   $K_{7, 4}$, and admits an induced monochromatic copy in some $B_{n, k}$ ($k \le n$) under every
   $2$-coloring;
2. `subsetIncidenceGraph 4 2` ($B_{4, 2}$) is bipartite, has `12` edges, admits no induced
   embedding into $K_{4, 6}$, and admits an induced monochromatic copy in
   $B_{R_{3, 6}(9), 3}$ under every $2$-coloring;
3. `⊤ : SimpleGraph (Fin 3)` ($K_3$) is non-bipartite and fails the induced $B_{n, k}$ Ramsey
   property for all $n, k \in \mathbb{N}$. -/
theorem exists_nontrivial_induced_bipartite_ramsey_benchmarks :
    (smallBipartiteGraph.IsBipartite ∧
      #smallBipartiteGraph.edgeFinset = 5 ∧
      IsEmpty (smallBipartiteGraph ↪g completeBipartiteGraph (Fin 7) (Fin 4)) ∧
      ∃ n k : ℕ, k ≤ n ∧ ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
        ∃ c : Fin 2, HasInducedMonoCopy (subsetIncidenceGraph n k) smallBipartiteGraph col c) ∧
    ((subsetIncidenceGraph 4 2).IsBipartite ∧
      #(subsetIncidenceGraph 4 2).edgeFinset = 12 ∧
      IsEmpty (subsetIncidenceGraph 4 2 ↪g completeBipartiteGraph (Fin 4) (Fin 6)) ∧
      ∀ col : (subsetIncidenceGraph (hypergraphRamseyNumber 3 6 9) 3).EdgeLabeling (Fin 2),
        ∃ c : Fin 2, HasInducedMonoCopy
          (subsetIncidenceGraph (hypergraphRamseyNumber 3 6 9) 3)
          (subsetIncidenceGraph 4 2) col c) ∧
    (¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite ∧
      ¬ ∃ n k : ℕ, ∀ col : (subsetIncidenceGraph n k).EdgeLabeling (Fin 2),
        ∃ c : Fin 2, HasInducedMonoCopy (subsetIncidenceGraph n k)
          (⊤ : SimpleGraph (Fin 3)) col c) := by
  refine ⟨⟨isBipartite_smallBipartiteGraph, card_edgeFinset_smallBipartiteGraph,
      isEmpty_embedding_smallBipartiteGraph_completeBipartiteGraph (Fin 7) (Fin 4),
      exists_induced_mono_smallBipartiteGraph_le⟩,
    ⟨isBipartite_subsetIncidenceGraph 4 2, card_edgeFinset_subsetIncidenceGraph_four_two,
      isEmpty_embedding_subsetIncidenceGraph_four_two_completeBipartiteGraph (Fin 4) (Fin 6),
      induced_subsetIncidenceGraph_four_two_explicit⟩,
    ⟨not_isBipartite_top_fin_three, not_exists_induced_mono_top_fin_three⟩⟩

end ConverseAndBenchmarks

end Papers.arxiv_2401_04922
