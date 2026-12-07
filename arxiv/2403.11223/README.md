# Obligatory Hypergraphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Christian Reiher, *"Obligatory hypergraphs"* (`arXiv:2403.11223v1`), in Lean 4 on canonical `Mathlib` and `PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Obligatory hypergraphs*
- **Author(s)**: Christian Reiher
- **Copyright**: Copyright © 2024 Christian Reiher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.11223 (`arXiv:2403.11223v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, fact, corollary, claim, and theorem in the compiled paper (`arXiv:2403.11223v1`, §1–§2) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the cited Erdős–Hajnal characterization of obligatory graphs (Theorem 1.1) via shift graphs of arbitrarily large odd girth and uncountable chromatic number alongside continuous elementary submodel chains. Zero external `megatheorem` axioms and zero conditional conjecture hypotheses are used.

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations (`Papers.arxiv_2403_11223`) |
|:--- |:--- |:--- |
| §1 Definitions: $k$-uniform chromatic number $\chi(H)$ & obligatory hypergraphs | `Papers/arxiv_2403_11223/Defs.lean` | `CardinalColorable`, `cardinalChromaticNumber`, `IsObligatory` |
| §1 Mubayi graph expansions $F^{(k)}$, $K^{(k)}_{n,n}$, $C^{(k)}_\ell$ | `Papers/arxiv_2403_11223/Defs.lean` | `graphExpansion`, `graphExpansion_isUniform`, `graphExpansionEdgeEquiv`, `graphExpansion_edge_subset`, `graphExpansion_edge_inter`, `completeBipartiteExpansion`, `cycleExpansion` |
| §1 Shift graphs & Erdős–Rado stepping-up (for Theorem 1.1) | `Papers/arxiv_2403_11223/ShiftGraphOddGirth.lean` | `shiftGraph`, `shiftGraph_odd_walk_length_ge`, `two_mul_add_one_le_eoddGirth_shiftGraph`, `erdos_rado_countable`, `aleph_one_le_chromaticNumber_shiftGraph` |
| §1 Theorem 1.1 (Erdős–Hajnal obligatory graph characterization) | `Papers/arxiv_2403_11223/ErdosHajnal.lean` | `countable_chromatic_of_completeBipartite_free`, `completeBipartite_two_isObligatory`, `isBipartite_isObligatory`, `erdos_hajnal_obligatory_iff`, `erdos_hajnal_graphExpansion_two_obligatory_iff` |
| §2 Fact 2.1 & Corollary 2.2 (Zykov submultiplicativity) | `Papers/arxiv_2403_11223/Defs.lean` | `zykov_product`, `zykov_diff_uncountable` |
| §2 Delta systems, $H^{(\ell)}$, Claim 2.1 | `Papers/arxiv_2403_11223/DeltaSystemsAndChain.lean` | `IsDeltaSystem`, `rootHypergraph`, `rootHypergraph_isUniform`, `claim_2_1_rootHypergraph_countable`, `claim_2_1_upper_edges_countable` |
| §2 Continuous elementary submodel chain & Claim 2.2 | `Papers/arxiv_2403_11223/DeltaSystemsAndChain.lean` | `hypergraphLang`, `hypergraphStructure`, `exists_continuous_elementary_chain`, `claim_2_2_large_layer_intersection` |
| §1–§2 Theorem 1.2 & Even-Cycle Expansion Corollary | `Papers/arxiv_2403_11223/MainTheorem.lean` | `completeBipartiteExpansion_isObligatory`, `isBipartite_graphExpansion_isObligatory`, `even_cycleExpansion_isObligatory` |
