# Minimum Degree Conditions for Graph Rigidity (`arXiv:2412.14364`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Michael Krivelevich, Alan Lew, and Peleg Michaeli**,
*Minimum degree conditions for graph rigidity*, `arXiv:2412.14364v1` (2024)
(`https://arxiv.org/abs/2412.14364v1`), *Bulletin of the London Mathematical Society* (2026),
DOI `https://doi.org/10.1112/blms.70279`.

## Scope

All definitions, intermediate claims, lemmas, propositions, corollaries, and main theorems of the
source paper (`dirac.tex`) live in
`namespace Papers.arxiv_2412_14364` (exported via `Papers/arxiv_2412_14364.lean`) and are proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom
axioms, zero external megatheorems, and zero assumed conjecture hypotheses. Conjecture 1 is
formalized as the proposition `MinDegreeRigidityConjecture` (and pointwise
`MinDegreeRigidityConjectureAt n d`) and proved in the small-dimension regime of Theorem 1.1
(`minDegreeRigidityConjectureAt_of_small_dim`).

## Source & Attribution

- **Title**: *Minimum degree conditions for graph rigidity*
- **Author(s)**: Michael Krivelevich, Alan Lew, Peleg Michaeli
- **Copyright**: Copyright © 2024–2026 Michael Krivelevich, Alan Lew, Peleg Michaeli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.14364v1 (`arXiv:2412.14364v1`, 2024); DOI: https://doi.org/10.1112/blms.70279; Bulletin of the London Mathematical Society (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2412_14364.lean` | Umbrella module re-exporting all formalization modules |
| `Papers/arxiv_2412_14364/Preliminaries.lean` | Sections 1–2: $d$-closure (`rigidityClosure`, `IsRigidityClosed`), $0$-extension (Lemmas 2.1–2.2), $d$-connectivity and overlapping cliques $\mathrm{OK}_{m,n,d}$, Conjecture 1, strong $d$-rigid partitions (Theorem 2.3), pseudocomplete colorings and $\psi_s(K_{d,n})$ sharpness, Chernoff (Theorem 2.4) and Azuma-without-replacement (Lemma 2.5) bounds |
| `Papers/arxiv_2412_14364/SmallDimension.lean` | Section 3: simplicial vertices in $d$-closed graphs (Lemmas 3.1–3.3), clique absorption (Lemma 3.4), and Theorem 1.1 |
| `Papers/arxiv_2412_14364/UniformSubsetExpansion.lean` | Section 4.1: external neighborhoods, expansion of uniform random subsets (Lemma 4.4), probability vector $\mathbf{q}$ (Claim 4.5), and product measure `randomColMeasure` |
| `Papers/arxiv_2412_14364/RandomColoringCoupling.lean` | Section 4.1: deterministic high-degree pair hitting, Chernoff class-size bounds, and three-stage hypergeometric subset coupling |
| `Papers/arxiv_2412_14364/PseudocompleteColoring.lean` | Section 4.1 & Section 1: full distributional random $(d+1)$-coloring lemma (Lemma 4.3) and Theorem 1.3 on the pseudoachromatic number |
| `Papers/arxiv_2412_14364/BipartiteAdjustment.lean` | Section 4.1: greedy vertex-moving bipartition adjustment, neighbor-hitting Claims 4.6–4.7, and deterministic strong $d$-rigid partition gluing |
| `Papers/arxiv_2412_14364/CloseToBipartite.lean` | Section 4.1: Proposition 4.1 constructing strong $d$-rigid partitions in graphs $\beta$-close to bipartite |
| `Papers/arxiv_2412_14364/RegularityLemma.lean` | Section 4.2: bipartite edit distance (`IsBetaFarBipartite`, `IsBetaCloseBipartite`), pair density and regularity, super-regular subtriples (Lemma 4.8), and degree-form Szemerédi Regularity Lemma (Lemma 4.9) |
| `Papers/arxiv_2412_14364/RegularityTriple.lean` | Section 4.2: pure and reduced graphs (Lemma 4.10, Corollary 4.11), triangle-free stability (Theorem 4.13), Lemma 4.14, Lemma 4.12, and Corollary 4.15 |
| `Papers/arxiv_2412_14364/LargeDimension.lean` | Section 4.2.1–4.2.2: Claims 4.17–4.18, super-regular tripartite rigid partitions (Proposition 4.16), $0$-extension absorption (Lemma 4.19), and Proposition 4.2 |
| `Papers/arxiv_2412_14364/RigidityThreshold.lean` | Sections 1 & 4: Theorem 1.2, necessary edge condition and Figure 1 (`graphRigidity` & curve intersection), and non-complete intended-domain witnesses |

## Source Correspondence

| Source Item (`dirac.tex`) | Lean Declaration(s) (`Papers.arxiv_2412_14364`) | Module |
|:--- |:--- |:--- |
| Section 1: $d$-connectivity & overlapping cliques $\mathrm{OK}_{m,n,d}$ | `SimpleGraph.IsVertexConnected`, `isVertexConnected_of_isRigidGraph`, `isVertexConnected_of_minDegree_ge`, `overlappingCliques`, `isRigidGraph_overlappingCliques`, `overlappingCliques_minDegree_even`, `isVertexConnected_overlappingCliques`, `not_isVertexConnected_succ_overlappingCliques` | `Preliminaries` |
| Conjecture 1 | `MinDegreeRigidityConjectureAt`, `MinDegreeRigidityConjecture` | `Preliminaries` |
| Section 1 & Figure 1 | `card_edgeFinset_add_choose_ge_of_isRigidGraph`, `connectivityMinDegBound`, `edgeCountMinDegBound`, `card_edgeFinset_ge_of_minDegree_ge_edgeCountBound`, `minDegBounds_eq_iff_and_intersection`, `graphRigidity`, `graphRigidity_top`, `graphRigidity_overlappingCliques` | `RigidityThreshold` |
| Theorem 1.1 | `isRigidGraph_of_minDegree_ge_small_dim`, `minDegreeRigidityConjectureAt_of_small_dim` | `SmallDimension` |
| Theorem 1.2 | `exists_isRigidGraph_of_minDegree_ge` | `RigidityThreshold` |
| Theorem 1.3 & $K_{d,n}$ sharpness | `exists_pseudoachromaticNumber_ge`, `minDegree_completeBipartiteGraph`, `pseudoachromaticNumber_completeBipartiteGraph` | `PseudocompleteColoring`, `Preliminaries` |
| Lemma 2.1 | `adj_of_isRigidityClosed_common_clique_neighbors` | `Preliminaries` |
| Lemma 2.2 | `isRigidGraph_zeroExtension`, `isRigidGraph_induce_insert_of_degreeIn_ge` | `Preliminaries` |
| Theorem 2.3 | `isRigidGraph_of_admitsStrongRigidPartition` | `Preliminaries` |
| Theorem 2.4 | `chernoff_binomial_lower_tail` | `Preliminaries` |
| Lemma 2.5 | `azuma_without_replacement` | `Preliminaries` |
| Lemma 3.1 | `exists_isSimplicialVertex_of_isRigidityClosed` | `SmallDimension` |
| Lemma 3.2 | `card_edgeFinset_orderingSubgraph_le` | `SmallDimension` |
| Lemma 3.3 | `exists_perm_card_edgeFinset_orderingSubgraph_ge` | `SmallDimension` |
| Lemma 3.4 | `eq_top_of_isRigidityClosed_exists_clique` | `SmallDimension` |
| Proposition 4.1 | `admitsStrongRigidPartition_of_isBetaCloseBipartite` | `CloseToBipartite` |
| Proposition 4.2 | `isRigidGraph_of_isBetaFarBipartite` | `LargeDimension` |
| Lemma 4.3 | `exists_random_coloring_distribution`, `exists_random_pseudocomplete_coloring_of_eps`, `exists_random_pseudocomplete_coloring` | `PseudocompleteColoring` |
| Lemma 4.4 | `card_filter_externalNeighbors_ge_of_powersetCard` | `UniformSubsetExpansion` |
| Claim 4.5 | `randomColWeight_bounds` | `UniformSubsetExpansion` |
| Claim 4.6 | `claim_close_common_neighbor_prob` | `BipartiteAdjustment` |
| Claim 4.7 | `claim_close_cross_neighbor_prob` | `BipartiteAdjustment` |
| Lemma 4.8 | `exists_superRegular_subtriple` | `RegularityLemma` |
| Lemma 4.9 | `szemeredi_regularity_degree_version` | `RegularityLemma` |
| Lemma 4.10 | `card_edgeFinset_regularityPureGraph_ge` | `RegularityTriple` |
| Corollary 4.11 | `card_edgeFinset_regularityReducedGraph_ge` | `RegularityTriple` |
| Lemma 4.12 | `not_cliqueFree_three_regularityReducedGraph` | `RegularityTriple` |
| Theorem 4.13 | `triangleFree_isBetaCloseBipartite` | `RegularityTriple` |
| Lemma 4.14 | `isBetaCloseBipartite_of_regularityReducedGraph` | `RegularityTriple` |
| Corollary 4.15 | `exists_superRegular_triple_of_isBetaFarBipartite` | `RegularityTriple` |
| Proposition 4.16 | `admitsStrongRigidPartition_of_superRegular_triple` | `LargeDimension` |
| Claim 4.17 | `claim_neighbor_in_color_inter_part` | `LargeDimension` |
| Claim 4.18 | `claim_edge_between_colored_neighborhoods` | `LargeDimension` |
| Lemma 4.19 | `exists_degreeIn_ge_of_minDegree_ge` | `LargeDimension` |
