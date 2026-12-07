# `arxiv-2401.04922` — The Induced Bipartite Ramsey Theorem: An Exposition

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

> William Gasarch and Gary Peng, *"The Induced Bipartite Ramsey Theorem: An Exposition"* (`arXiv:2401.04922`, `main.tex`).

## Formalization Notes

Source: `main.tex` (*"The Induced Bipartite Ramsey Theorem: An Exposition"*, William Gasarch and Gary Peng, `arXiv:2401.04922`).

None.

## Source & Attribution

- **Title**: *The Induced Bipartite Ramsey Theorem: An Exposition*
- **Author(s)**: William Gasarch, Gary Peng
- **Copyright**: Copyright © 2024 William Gasarch, Gary Peng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.04922 (`arXiv:2401.04922v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For integers $n, k \in \mathbb{N}$, the subset-incidence bipartite graph $B_{n, k}$ (`subsetIncidenceGraph n k`) has left vertex set `Fin n`, right vertex set `SubsetVertex n k` consisting of all $k$-element subsets of `Fin n`, and edges joining $x \in \mathrm{Fin}\,n$ to $X \in \binom{\mathrm{Fin}\,n}{k}$ whenever $x \in X$. While every $2$-coloring of a sufficiently large complete bipartite graph $K_{n, k}$ contains a monochromatic (necessarily induced) copy of $K_{a, b}$ (Theorem 3.5), complete bipartite hosts cannot contain non-complete bipartite graphs such as $B_{4, 2}$ as induced subgraphs.

Gasarch and Peng give a self-contained exposition of the Induced Bipartite Ramsey Theorem using the subset-incidence graphs $B_{n, k}$:
1. Using the $a$-ary hypergraph Ramsey theorem (Theorem 3.3, $R_{a, c}(k)$), every $2$-coloring of $B_{R_{3, 6}(9), 3}$ admits an induced monochromatic copy of $B_{4, 2}$ via three explicit gap-insertion embeddings $B_{4, 2} \hookrightarrow_g B_{9, 3}$ (Theorem 4.1).
2. Generalizing the gap-insertion construction to $s = a b + b - 1$ and $k = 2b - 1$ shows that every $2$-coloring of $B_{R_{2b - 1, 2 \binom{2b - 1}{b}}(a b + b - 1),\, 2b - 1}$ contains an induced monochromatic copy of $B_{a, b}$ for all $1 \le b \le a$, with degenerate cases $b = 0$ and $a < b$ also covered (Theorem 5.1).
3. Every finite bipartite graph $G = (C, D, E)$ embeds as an induced subgraph of $B_{2|C| + |D|, |C| + 1}$ (Lemma 6.2; exemplified by a five-edge graph $G$ embedding into $B_{7, 4}$ and $B_{8, 4}$ in Proposition 6.1).
4. Combining Lemma 6.2 and Theorem 5.1 yields the Induced Bipartite Ramsey Theorem (Theorem 6.3): for every finite bipartite graph $G$, there exist $n, k \in \mathbb{N}$ (with $k \le n$) such that every $2$-coloring of the edges of $B_{n, k}$ admits an induced monochromatic copy of $G$. Conversely, any finite simple graph satisfying this property must be bipartite.

## Module Structure

- `Papers/arxiv_2401_04922.lean`: Top-level umbrella re-exporting all modules below.
- `Papers/arxiv_2401_04922/Defs.lean`: Explicit bipartite graphs `fromBipartiteSet` on `A ⊕ B`, coloring-induced bipartite decomposition (`isoFromBipartiteSetOfColoring`, `exists_fin_iso_fromBipartiteSet_of_isBipartite`), subset-incidence graphs `subsetIncidenceGraph n k` ($B_{n, k}$) with edge count $k \binom{n}{k}$ (`card_edgeFinset_subsetIncidenceGraph`), part-preserving induced embeddings, induced monochromatic copy predicates (`HasInducedMonoCopy`), all seven preliminary figure benchmarks (Figures 2.1–2.7), $a$-uniform hypergraphs and Ramsey numbers $R_{a, c}(k)$ (`exists_hypergraph_homogeneous_set`, `hypergraphRamseyNumber`), and the quantitative two-color Bipartite Ramsey Theorem for $K_{a, b}$ inside $K_{a 2^{2b}, 2b}$ (`hasInducedMonoCopy_completeBipartiteGraph_explicit`, `bipartite_ramsey_explicit`, `exists_bipartite_ramsey`, Theorem 3.5).
- `Papers/arxiv_2401_04922/InducedSubsetRamsey.lean`: Subgraph containment $B_{n, k} \subseteq K_{n, \binom{n}{k}}$ and induced non-embeddability of $B_{4, 2}$ into any $K_{A, B}$ (`isEmpty_embedding_subsetIncidenceGraph_four_two_completeBipartiteGraph`), the three explicit induced embeddings $B_{4, 2} \hookrightarrow_g B_{9, 3}$ (`figFourThreeEmbedding`, `figFourFourEmbedding`, `figFourFiveEmbedding`), Theorem 4.1 (`induced_subsetIncidenceGraph_four_two_explicit`, `exists_induced_subsetIncidenceGraph_four_two`), and the general gap-insertion construction proving Theorem 5.1 (`induced_subsetIncidenceGraph_explicit`, `exists_induced_subsetIncidenceGraph`, `exists_induced_subsetIncidenceGraph_all`).
- `Papers/arxiv_2401_04922/BipartiteEmbedding.lean`: The five-edge benchmark graph `smallBipartiteGraph` (Figure 6.1), proof that it admits no induced embedding into any $K_{A, B}$, explicit induced embeddings into $B_{7, 4}$ (`smallBipartiteEmbeddingSevenFour`, Figure 6.2) and $B_{8, 4}$ (`smallBipartiteEmbeddingEightFour`), Lemma 6.2 (`embeddingSubsetIncidenceOfFinBipartite`, `exists_pos_embedding_subsetIncidence_fromBipartiteSet`, `exists_pos_embedding_subsetIncidence_of_isBipartite`), and the converse characterization `isBipartite_iff_exists_embedding_subsetIncidenceGraph` with $K_3$ sharpness witness (`isEmpty_embedding_top_fin_three_subsetIncidenceGraph`).
- `Papers/arxiv_2401_04922/MainTheorem.lean`: Proposition 6.1 (`induced_mono_smallBipartiteGraph_explicit`, `exists_induced_mono_smallBipartiteGraph`), Main Theorem 6.3 (`induced_mono_fromBipartiteSet_explicit`, `exists_induced_mono_fromBipartiteSet`, `exists_induced_mono_of_isBipartite`, `exists_induced_mono_of_isBipartite_le`, `exists_induced_mono_of_isBipartiteWith`), the sharp equivalence `exists_induced_mono_subsetIncidenceGraph_iff_isBipartite`, and intended-domain non-vacuity and sharpness benchmarks (`exists_nontrivial_induced_bipartite_ramsey_benchmarks`).

## Upstream Infrastructure Reuse

Built directly on canonical `Mathlib` and `PaperLib` carriers and theorems:
- `Mathlib.Combinatorics.SimpleGraph.Bipartite` (`SimpleGraph.IsBipartite`, `SimpleGraph.IsBipartiteWith`, `completeBipartiteGraph`)
- `Mathlib.Combinatorics.SimpleGraph.Copy` (`SimpleGraph.Embedding` `↪g`, `SimpleGraph.Iso` `≃g`, `SimpleGraph.IsIndContained` `⊴`, `SimpleGraph.IsContained` `⊑`)
- `Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling` (`SimpleGraph.EdgeLabeling`, `SimpleGraph.EdgeLabeling.labelGraph`)
- `PaperLib.Combinatorics.Ramsey.HypergraphRamsey` (`Finset.IsUniformMono`, `Finset.IsHypergraphRamsey`, `Finset.hypergraphRamsey`, `Finset.exists_isHypergraphRamsey`)
