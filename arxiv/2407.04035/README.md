# A Remark on the Whitney Broken Circuit Theorem (`arXiv:2407.04035v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Paula M. S. Fialho, Emanuel Juliano, and Aldo Procacci, *"A remark on the Whitney Broken Circuit Theorem"* (`arXiv:2407.04035v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A remark on the Whitney Broken Circuit Theorem*
- **Author(s)**: Paula M. S. Fialho, Emanuel Juliano, Aldo Procacci
- **Copyright**: Copyright © 2024 Paula M. S. Fialho, Emanuel Juliano, Aldo Procacci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.04035 (`arXiv:2407.04035v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Every definition, construction, proposition, theorem, remark, and proof from the compiled preprint (`arXiv:2407.04035v1`, Sections 1–2 and Appendix) is formalized inside `namespace Papers.arxiv_2407_04035` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars or unproved hypotheses:

1. **Subset expansion, broken circuits, and partition schemes (Section 1)**:
   - Cut characterization of connectivity (`connected_iff_exists_edge_between_bipartition`, `connected_iff_exists_mem_edgeSet_between_bipartition`), proper `q`-colorings (`properColorings`), and the classical subset expansion of `SimpleGraph.chromaticPolynomial` (`properColorings_card_eq_sum_powerset`, `chromaticPolynomial_eq_sum_powerset`).
   - Polymers $\mathrm{C}_{\mathbb{V}}$ (`polymers`), connected spanning subgraphs $\mathcal{C}_{\mathbb{G}|_R}$ (`connectedSpanningSubgraphs`), spanning trees $\mathcal{T}_{\mathbb{G}|_R}$ (`spanningTrees`), forests $\mathcal{F}_{\mathbb{G}}$ (`forests`), simple and broken circuits (`IsSimpleCircuit`, `IsBrokenCircuit`), and broken-circuit-free forests $\mathcal{F}^*_{\mathbb{G}}$ (`brokenCircuitFreeForests`).
   - Local and global partition schemes (`LocalPartitionScheme`, `PartitionScheme`, Definition 1.2), the component-tree bijection on forests (`forestsEquivSigmaPolymerTrees`), and scheme-free forests $\mathcal{F}^{\mathbf{m}}_{\mathbb{G}}$ (`schemeFreeForests`).
2. **Antiferromagnetic Potts model and hard-core polymer gas (Section 2 & Appendix)**:
   - Finite-temperature $q$-state Potts energy, partition function, and Gibbs distribution (`pottsEnergy`, `pottsPartition`, `pottsProb`), together with the extended-real zero-temperature model (`pottsZeroTempPartition`, `pottsZeroTempProb`), exact equality with `SimpleGraph.chromaticPolynomial`, and analytic $\beta \to +\infty$ (`Filter.atTop`) limits in the antiferromagnetic regime $J < 0$ (`tendsto_pottsPartition_atTop_of_neg`, `tendsto_pottsProb_atTop_of_neg`).
   - Complete Appendix Mayer cluster expansion (`expNegENNReal_sum_eq_sum_mayerActivity`), color-summation identities (`sum_prod_edgeKronecker_eq_q`, `sum_mayerActivity_eq`), and Proposition 2.1 expressing the zero-temperature Potts partition function and chromatic polynomial via the hard-core polymer gas partition function $\Xi_{\mathbb{G}}(q)$ (`polymerActivity`, `polymerPartition`, `pottsZeroTempPartition_eq_polymerPartition`, `chromaticPolynomial_eval_nat_eq_polymerPartition`).
3. **Minimal-tree partition scheme and broken-circuit-free forests (Section 1)**:
   - Explicit construction of the minimal-tree partition scheme $\bm{\mu}$ (`minimalTreeGraph`, `minimalTreeLocalScheme`, `minimalTreeScheme`) from a linear order on `G.edgeSet`, proof of unique interval membership (`existsUnique_spanningTree_minimalTreeGraph`), nonemptiness of `PartitionScheme G` (`instNonemptyPartitionScheme`), and exact identity $\mathcal{F}^{\bm{\mu}}_{\mathbb{G}} = \mathcal{F}^*_{\mathbb{G}}$ (`schemeFreeForests_minimalTreeScheme_eq_brokenCircuitFreeForests`).
4. **Penrose tree-graph identity, main theorem, and Whitney's Broken Circuit Theorem (Sections 1–2)**:
   - Proposition 2.2 (`penrose_identity_localScheme`, `penrose_identity`, `penrose_identity_edgeSet`), specialization to $w_e = -1$ (`sum_connectedSpanningSubgraphs_neg_one_pow`, `polymerActivity_eq_sum_schemeFixedTrees`), and reduction of $\Xi_{\mathbb{G}}(q)$ to $\mathcal{F}^{\mathbf{m}}_{\mathbb{G}}$ (`polymerPartition_eq_sum_schemeFreeForests`).
   - Theorem 1.3 (`chromaticPolynomial_eval_nat_eq_sum_schemeFreeForests`, `chromaticPolynomial_eq_sum_schemeFreeForests`, `chromaticPolynomial_aeval_eq_sum_schemeFreeForests`), establishing $P_{\mathbb{G}}(q) = q^{|\mathbb{V}|} \sum_{F \in \mathcal{F}^{\mathbf{m}}_{\mathbb{G}}} (-1/q)^{|F|}$ for any partition scheme $\mathbf{m}$ and nonzero $q$ over an arbitrary field, as well as the exact polynomial identity in $\mathbb{Z}[X]$.
   - Section 1 Remark: scheme-invariance of size-$k$ forest counts (`coeff_chromaticPolynomial_eq_schemeFreeForests_card`, `card_schemeFreeForests_filter_card_eq`) paired with two explicit partition schemes on $K_3$ (`triangleScheme₁_ne_triangleScheme₂`, `schemeFreeForests_triangleScheme_ne`) demonstrating that $\mathcal{F}^{\mathbf{m}}_{\mathbb{G}}$ itself depends nontrivially on $\mathbf{m}$.
   - Theorem 1.1 (`whitney_broken_circuit_theorem`, `chromaticPolynomial_eq_sum_brokenCircuitFreeForests`), recovering Whitney's Broken Circuit Theorem via $\mathbf{m} = \bm{\mu}$.

## Module Structure

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2407_04035.lean` | Top-level umbrella module exporting all formalized definitions and theorems |
| `Papers/arxiv_2407_04035/Defs.lean` | Graphs, colorings, subset expansion `(1.2)`, polymers `(1.1)`, forests, broken circuits, Definition 1.2 (`PartitionScheme`), and `schemeFreeForests` |
| `Papers/arxiv_2407_04035/PottsPolymer.lean` | Potts model `(2.1)`–`(2.3)` and zero-temperature limits, Appendix Mayer expansion `(A.1)`–`(A.5)`, and Proposition 2.1 `(2.4)`–`(2.6)` |
| `Papers/arxiv_2407_04035/MinimalTree.lean` | Minimal-tree partition scheme $\bm{\mu}$, interval-partition validity, and $\mathcal{F}^{\bm{\mu}}_{\mathbb{G}} = \mathcal{F}^*_{\mathbb{G}}$ |
| `Papers/arxiv_2407_04035/PenroseIdentity.lean` | Boolean subgraph interval bijection, Proposition 2.2 `(2.7)`, and specialization `(2.8)`–`(2.10)` |
| `Papers/arxiv_2407_04035/MainTheorem.lean` | Theorem 1.3 `(1.5)`, coefficient scheme-invariance and $K_3$ witness, `(1.6)`, and Whitney's Broken Circuit Theorem 1.1 `(1.3)` |
| `## Formalization Notes` | Formalization notes record (`None.`) |
