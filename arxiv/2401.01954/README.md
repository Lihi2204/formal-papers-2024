# Word-Representability of Graphs with respect to Split Recomposition (`arXiv:2401.01954v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All 24 numbered statements (Theorems 1–12, Corollaries 1–7, Propositions 1–3, Lemmas 1–2) and supporting results are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The following standing conventions and side conditions from the source preprint are stated explicitly in the Lean signatures:

- **Active (non-isolated) marked vertices and nonempty vertex parts $V, V'$**: Section 2 of the preprint restricts attention to connected graphs, and Remark 1 uses neighbors $b \in N_G(m)$ and $b' \in N_{G'}(m')$ to embed $G$ and $G'$ as induced subgraphs of the split recomposition $G \odot G'$. In Lean, these hypotheses are stated explicitly wherever the induced-subgraph lower bound via Remark 1 is used:
  - **Corollary 1** (`repNumber_splitRecomp`, `repNum_splitRecomp`): explicitly assumes `hb : ∃ b : V, G.Adj (.inl b) (.inr ())` and `hb' : ∃ b' : V', G'.Adj (.inl b') (.inr ())` (with `repNumber_splitRecomp_of_connected` deriving them from `G.Connected`, `G'.Connected`, `[Nonempty V]`, and `[Nonempty V']`). The upper bound `repNumber_splitRecomp_le` holds without these hypotheses.
  - **Theorem 6** (`prn_splitRecomp_of_source_sink`, `permRepNum_splitRecomp_of_source_sink`) and **Corollary 5** (`IsBipartite.prn_splitRecomp`, `permRepNum_splitRecomp_of_bipartite`): explicitly assume `hN : ∃ a : V, G.Adj (.inr ()) (.inl a)` and `hN' : ∃ a' : V', G'.Adj (.inr ()) (.inl a')`.
  - **Theorem 7** (`prn_splitRecomp_of_allAdjacent`, `permRepNum_splitRecomp_of_allAdjacent`): explicitly assumes `[Nonempty V] [Nonempty V']` so that an all-adjacent marked vertex has at least one neighbor and both components embed into `splitRecomp G G'`.
  - **Theorem 10** (`main_charc_isComparabilityGraph_iff`, `main_charc_prn`, `main_charc_permRepNum`): explicitly assumes `[Nonempty V] [Nonempty V']` alongside Section 2's standing connectedness assumptions `G.Connected` and `G'.Connected`.
- **Word-representability domain in Theorem 2 (`repNumber_eq`, `repNum_eq`)**: Because `repNumber G` (and canonical `SimpleGraph.repNum`) is total on all finite graphs and defaults to `0` on non-word-representable graphs, `SplitDecompTree.repNumber_eq` and `SplitDecompTree.repNum_eq` explicitly assume `IsWordRepresentable G` (resp. `G.IsWordRepresentable`), matching the preprint's domain for $\mathcal{R}(G)$.
- **Empty-type convention between `prn` and canonical `SimpleGraph.permRepNum`**: On every nonempty vertex type (`[Nonempty V]`), `prn G = G.permRepNum` identically (`prn_eq_permRepNum`), including on non-comparability graphs where both equal `0`. On an empty vertex type (`[IsEmpty V]`), `prn G = 0` (`prn_eq_zero_of_isEmpty`, since `0` permutations vacuously represent the empty graph), whereas `G.permRepNum = 1` (`permRepNum_eq_one_of_isEmpty`, since `SimpleGraph.IsPermKRepresentable` requires `1 ≤ k` and the unique empty graph equals `⊤`).

## Source & Attribution

- **Title**: *Word-Representability of Graphs with respect to Split Recomposition*
- **Author(s)**: Tithi Dwary, K. V. Krishna
- **Copyright**: Copyright © 2024 Tithi Dwary, K. V. Krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.01954 (`arXiv:2401.01954v1`); arXiv cs.DM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, remarks, examples, lemmas, propositions, theorems, and corollaries in Sections 2–5 of `arXiv:2401.01954v1` inside `namespace Papers.arxiv_2401_01954` (with exact equivalences and headline restatements on the canonical `PaperLib.Combinatorics.WordRepresentable` carriers in `CanonicalBridge.lean`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 6 (`Conclusion`) is prose-only commentary and open problems.

## Section-to-Module Map

Using the `llncs` per-environment numbering of `paper.tex`:

| Source Section | Source Items | Lean 4 Module(s) |
|---|---|---|
| Section 2 (`Preliminaries`) | Subwords, alternation, $k$-uniformity, word-representability & $\mathcal{R}(G)$, permutation words & $\mathcal{R}^p(G)$, posets/realizers/dimension, splits, prime graphs, split components, split recomposition $G \odot G'$, Remark 1 | `Papers/arxiv_2401_01954/Words.lean`, `Papers/arxiv_2401_01954/WordsUniformity.lean`, `Papers/arxiv_2401_01954/WordRepresentability.lean`, `Papers/arxiv_2401_01954/SplitDecomposition.lean`, `Papers/arxiv_2401_01954/PermutationRepresentation.lean` |
| Section 3 (`Word-Representable Graphs`) | Remark 2, Theorem 1, Corollary 1, Theorem 2, Corollary 2, Cicerone–Di Stefano parity-graph split decomposition, Corollary 3 | `Papers/arxiv_2401_01954/SplitDecomposition.lean`, `Papers/arxiv_2401_01954/SplitRecomposition.lean`, `Papers/arxiv_2401_01954/SplitDecompositionTree.lean`, `Papers/arxiv_2401_01954/ParityGraphs.lean` |
| Section 4 (`Comparability Graphs`, Subsection 4.1) | Example 1 (Fig. 1), Theorem 3, Theorem 4, Remark 3, Corollary 4, Proposition 1 | `Papers/arxiv_2401_01954/ComparabilityRecomposition.lean` |
| Section 4 (`Comparability Graphs`, Subsection 4.2) | Lemma 1, Remark 4, Gallai unique transitive orientation & order-dimension invariance, Proposition 2, Lemma 2, Theorem 5, Theorem 6, Corollary 5 | `Papers/arxiv_2401_01954/PermutationRepresentation.lean`, `Papers/arxiv_2401_01954/ComparabilityUniqueOrientation.lean`, `Papers/arxiv_2401_01954/ComparabilityPrimeGraphs.lean`, `Papers/arxiv_2401_01954/ComparabilityPrimeExtension.lean`, `Papers/arxiv_2401_01954/ComparabilityPrimeExtensionStep.lean`, `Papers/arxiv_2401_01954/ComparabilityPrimeDeletion.lean`, `Papers/arxiv_2401_01954/ComparabilityGallaiOrientation.lean`, `Papers/arxiv_2401_01954/ComparabilityDimension.lean`, `Papers/arxiv_2401_01954/PrnHiraguchiExtension.lean`, `Papers/arxiv_2401_01954/PrnRecomposition.lean` |
| Section 4 (`Comparability Graphs`, Subsection 4.3) | Example 2 (Fig. 2), Theorem 7, Theorem 8, Theorem 9, Theorem 10, Corollary 6 | `Papers/arxiv_2401_01954/ComparabilityRecomposition.lean`, `Papers/arxiv_2401_01954/PrnCharacterization.lean` |
| Section 5 (`prn-Irreducible Graphs`: Definitions & Examples) | Definition 1, Remark 5, Example 3 ($H_{n,n}$), Example 4 ($C_{2n}$) | `Papers/arxiv_2401_01954/PrnIrreducible.lean` |
| Section 5 (`prn-Irreducible Graphs`: Recomposition) | Proposition 3, Corollary 7, Theorem 11, Examples 5–6, Theorem 12 | `Papers/arxiv_2401_01954/PrnIrreducible.lean`, `Papers/arxiv_2401_01954/PrnIrreducibleRecomposition.lean` |
| Canonical Carrier Bridge | Exact equivalences with `PaperLib.Combinatorics.WordRepresentable.{Basic,Comparability}` & `SimpleGraph.crownGraph`, plus canonical-carrier restatements of headline results | `Papers/arxiv_2401_01954/CanonicalBridge.lean` |
