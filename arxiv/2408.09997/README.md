# Forbidden Paths and Cycles in the Undirected Underlying Graph of a 2-qBMG (`arXiv:2408.09997v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Annachiara Korchmaros, *"Forbidden paths and cycles in the undirected underlying graph of a 2-quasi best match graph"* (`arXiv:2408.09997v1`, `manuscript.tex`).

## Formalization Notes

The notes below record mathematical statement discrepancies observed in the compiled source `manuscript.tex` (`arXiv:2408.09997v1`) under the paper's standing assumptions, together with formal counterexamples and sharp verified repairs in `Papers/arxiv_2408_09997/Errata.lean` under standard Lean axioms.

### 1. Corollary `cor:un2BMG-cograph` (`manuscript.tex:246–249`)

- **Compiled statement**: In the discussion immediately following the `P₄` classification theorem (`thm:P4-cases`, `manuscript.tex:246–249`), the manuscript asserts that because every 2-qBMG on four vertices with underlying graph $P_4$ contains a sink and 2-BMGs are sink-free 2-qBMGs, the underlying undirected graph of a 2-BMG is $P_4$-free, and states Corollary `cor:un2BMG-cograph`: *"The underlying undirected graph of a 2BMG is a cograph."*
- **Why the inference fails**: `2-BMG`s are not closed under induced subdigraphs (noted already in Section 1, `manuscript.tex:100`, and formalized as `exists_isTwoBMG_not_isTwoBMG_induce` in `Defs.lean`). While every `2-qBMG` inducing $P_4$ has a sink in the 4-vertex induced subdigraph, a vertex can be a sink inside an induced $P_4$ while still having an outgoing arc to a fifth vertex outside that $P_4$.
- **Formal counterexample (`Errata.lean`)**:
  - `p5ab` on `Fin 5` (`{0→1, 1→0, 2→1, 2→3, 3→4, 4→3}`) is a `2-BMG` (`isTwoBMG_p5ab`), and is in fact explicitly explained as `BMG(p5Tree, p5ParityColoring)` in the Remark accompanying Figure 2 (`fig:P5free`, `manuscript.tex:221–230`; formalized as `isExplainedByTwoBMG_p5ab` in `TreeWitnesses.lean`).
  - Its inclusive underlying undirected graph is `pathGraph 5`, which contains an induced $P_4$ on `{0, 1, 2, 3}` and is therefore not a cograph (`not_isCograph_p5ab`, `exists_isTwoBMG_not_isCograph`).
  - Specifically, `p5ab.induce {0, 1, 2, 3}` is isomorphic to `p4_4` (`nonempty_iso_p5ab_induce_p4_4`), whose vertex `3` is a sink in the induced $P_4$ (`isSink_p5ab_induce_three`, `not_isTwoBMG_p5ab_induce_first_four`), whereas the arc `3 → 4` removes the sink at `3` in `p5ab`.
- **Sharp verified repairs (`Errata.lean`)**:
  1. **Four-vertex `2-BMG`s (`IsTwoBMG.isCograph_of_card_le_four`)**: Every finite `2-BMG` with `Nat.card V ≤ 4` has a cograph inclusive underlying undirected graph.
  2. **Sink-free induced $P_4$ obstruction (`IsTwoQBMG.not_exists_sinkFree_induced_pathGraph_four` and `IsTwoQBMG.isCograph_of_forall_induce_not_isSink`)**: No `2-qBMG` contains an induced $P_4$ subdigraph without a sink; hence any `2-qBMG` whose every induced $P_4$ subdigraph is sink-free has a cograph inclusive underlying undirected graph.
  3. **Reciprocal `2-BMG`s (`IsReciprocalTwoBMG.isCograph_verified`)**: Every reciprocal (symmetric) `2-BMG` has a cograph inclusive underlying undirected graph (strictly contained in `2-BMG`s, as witnessed by `exists_isTwoBMG_not_isReciprocalTwoBMG`).

### 2. Seven-Vertex Example Induced Subset (`manuscript.tex:232–234`)

- **Compiled statement**: Immediately after the Remark accompanying Figure 2 (`fig:P5free`, `manuscript.tex:221–234`), the manuscript defines the 7-vertex `2-qBMG` on `{v₁, ..., v₇}` (`0, ..., 6` in `Fin 7`) with arc set
  `{v₅v₄, v₂v₁, v₃v₄, v₃v₂, v₄v₇, v₁v₆, v₃v₆, v₆v₁, v₇v₄}`
  and states that *"whose induced subgraph on $\{v_1,v_2,v_3,v_4,v_5\}$ coincides with $\overrightarrow{P}_5^{(a1)}$."*
- **Observed discrepancy**: On `{v₁, v₂, v₃, v₄, v₅}` (`{0, 1, 2, 3, 4}`), the symmetric pair `(v₁, v₆), (v₆, v₁)` and `(v₄, v₇)` lie outside `{0, 1, 2, 3, 4}`, leaving only the four arcs `{v₅v₄, v₂v₁, v₃v₄, v₃v₂}`. That induced subdigraph is isomorphic to the 4-arc representative `p5a` (`nonempty_iso_sevenVertexExample_induce_first_five_p5a`), not the 5-arc representative `p5a1` (`not_iso_sevenVertexExample_induce_first_five_p5a1`). Instead, the induced subdigraph on `{v₁, v₂, v₃, v₄, v₇}` (`{0, 1, 2, 3, 6}`) is isomorphic to `p5a1` (`nonempty_iso_induce_sevenVertexExample_p5a1` in `PathCases.lean`).
- **Amended 7-vertex variant (`Errata.lean`)**: Replacing the arc `v₅v₄` by `v₄v₅` and adding `v₁v₂` yields `sevenVertexExampleRepaired`, which remains a `2-qBMG` (`isTwoQBMG_sevenVertexExampleRepaired`) and induces `p5a1` directly on `{v₁, v₂, v₃, v₄, v₅}` (`nonempty_iso_sevenVertexExampleRepaired_induce_first_five_p5a1`).

### 3. Typographic Notation Note (`manuscript.tex:285–294`)

- In the $C_4$ classification theorem (`thm:C4-cases`, `manuscript.tex:281–295`), the ten 4-cycle `2-qBMG` representatives have their displayed labels printed as `\overrightarrow{P}_4^{(1)}, ..., \overrightarrow{P}_4^{(10)}` (`manuscript.tex:285–294`) rather than `\overrightarrow{C}_4^{(k)}`. Their edge sets and underlying $C_4$ classification are unaffected (`c4Representative` in `CycleCases.lean`).

## Source & Attribution

- **Title**: *Forbidden paths and cycles in the undirected underlying graph of a 2-quasi best match graph*
- **Author(s)**: Annachiara Korchmaros
- **Copyright**: Copyright © 2022 Annachiara Korchmaros (with source manuscript `\copyrightyear{2022}` and arXiv posting 2024)
- **Source**: https://arxiv.org/abs/2408.09997 (`arXiv:2408.09997v1`); DOI: https://doi.org/10.13140/RG.2.2.17623.69282; Published (`math.CO`, DOI `10.13140/RG.2.2.17623.69282`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results formalized in `Papers.arxiv_2408_09997` and in the companion `PaperLib` library module `PaperLib.Combinatorics.Domination.Biclique` are proved strictly under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), with zero `sorry`s and zero external axioms. Every formalizable mathematical definition, construction, example, remark witness, proposition, lemma, theorem, and corollary in Sections 1–4 of `manuscript.tex` is covered:

- Section 1 & Section 2 (`bg`): tree-free axioms `(N1)`–`(N3)`, `2-qBMG`, `2-BMG`, reciprocal `2-BMG`, non-hereditariness of `2-BMG`s, degenerate vs. disjoint-edge `2-qBMG`s, rooted phylogenetic trees, `lca`, `BMG`, `qBMG`, types `(F₁)`–`(F₃)` and the Schaller–Stadler–Hellmuth equivalence, orientations, conditions `(*)` and `(**)` with direct acyclicity proofs, and odd–even digraphs with Proposition 3.9 of Korchmaros (2021).
- Section 3 (`secindu`): `P₆`-freeness (`thm:P6free`), `C₆`-freeness (`thm:C6free`), odd-cycle freeness (`remA13052024`), classification of the 6 `P₅` `2-qBMG`s (`thm:P5`) with phylogenetic tree witnesses (`fig:P5free`), 7-vertex `2-qBMG` example, classification of the 4 `P₄` `2-qBMG`s with sinks (`thm:P4-cases`), counterexample `p5ab` and three adjusted formulations for `cor:un2BMG-cograph`, 3-vertex `2-qBMG`s (`prop:3vertices`) and 6 `P₃` representatives, `P₄`/`P₃` phylogenetic tree witnesses (`fig:P4-P3`), reciprocal `2-BMG` cographs, and the 10-class `C₄` classification (`thm:C4-cases`).
- Section 4: type `(A)` (`K ⊕ S`) digraphs, the 10-vertex type `(A)` example, vertex partitioning into connected type `(A)` `2-qBMG`s (`thm:connected-typeA`) built on the newly proved Liu–Zhou dominating-biclique theorem (`PaperLib.Combinatorics.Domination.Biclique`), induced biclique orientations (`prop:delta_bmg`), and dominating odd–even subgraphs under condition `(*)`.

Non-theorem speculative discussions in Section 5 (*Future directions*) are open research problems and are outside the proved theorem scope. As documented in `## Formalization Notes`, `cor:un2BMG-cograph` as stated for arbitrary `2-BMG`s is refuted by `p5ab` and replaced by three sharp verified theorems, and the 7-vertex example's `{v₁..v₅}` vs. `{v₁,v₂,v₃,v₄,v₇}` index discrepancy is resolved.

## Module Map

- `Papers/arxiv_2408_09997.lean`: Top-level export module for `Papers.arxiv_2408_09997`.
- `Papers/arxiv_2408_09997/Defs.lean`: `(N1)`–`(N3)`, `IsTwoQBMG`, `IsTwoBMG`, `IsReciprocalTwoBMG`, `IsDegenerate`, `twoDisjointArcsDigraph`, and inclusive simple-graph bridges.
- `Papers/arxiv_2408_09997/Phylogeny.lean`: `IsPhylogeneticRootedTree`, `lca`, `bestMatchDigraph`, `rootTruncationMap`, `sinkTruncationMap`, `quasiBestMatchDigraph`, `IsExplainedByTwoBMG`, `IsExplainedByTwoQBMG`.
- `Papers/arxiv_2408_09997/ForbiddenSubdigraphs.lean`: `typeF1Digraph`, `typeF2Digraph`, `typeF3Digraph`, `IsTypeF1`–`IsTypeF3`, and `isTwoQBMG_iff_no_typeF1_typeF2_typeF3`.
- `Papers/arxiv_2408_09997/ForbiddenInduced.lean`: `IsTwoQBMG.not_hasInducedPath_six`, `IsTwoQBMG.not_hasInducedCycle_six`, `IsTwoQBMG.not_hasInducedCycle_odd`, `isTwoQBMG_of_card_le_three`, `p3Representative`, and `IsReciprocalTwoBMG.isCograph`.
- `Papers/arxiv_2408_09997/PathCases.lean`: `p5Representative`, `existsUnique_iso_p5Representative`, `sevenVertexExample`, `p4Representative`, `existsUnique_iso_p4Representative`, and `exists_isSink_of_isTwoQBMG_of_iso_pathGraph_four`.
- `Papers/arxiv_2408_09997/CycleCases.lean`: `c4Representative` and `existsUnique_iso_c4Representative`.
- `Papers/arxiv_2408_09997/TreeWitnesses.lean`: `p5Tree`, `isExplainedByTwoBMG_p5ab`, `isExplainedByTwoQBMG_p5Representative`, `p4TreeWitnessDigraph`/`p4Tree`, and `p3TreeWitnessDigraph`/`p3Tree`.
- `Papers/arxiv_2408_09997/DominationDecomp.lean`: `IsTypeA`, `tenVertexExample`, `IsTwoQBMG.exists_typeA_partition`, `ConditionStar`, `ConditionStarStar`, acyclicity lemmas, `oddEvenDigraph`, Korchmaros (2021) Proposition 3.9, `IsTwoQBMG.isTwoQBMG_induce_of_isOrientationOfDigraph`, and `IsTwoQBMG.exists_oddEven_subgraph_dominating_biclique`.
- `Papers/arxiv_2408_09997/Errata.lean`: Counterexample `exists_isTwoBMG_not_isCograph`, three adjusted formulations, and 7-vertex example index analysis.
- `PaperLib/Combinatorics/Domination/Biclique.lean`: Paper-independent theory of `HasInducedPath`, `IsBiclique`, `IsBicliqueSet`, `IsConnBicliqueSet`, `IsTypeKS`, the Liu–Zhou dominating-biclique theorem, and recursive $K \oplus S$ partitions.

## Verification

Built and checked under Lean `v4.36.0` (`lake build`, `lake exe runLinter`, `lake exe module-system`, and `lake exe axioms` confirming `[propext, Classical.choice, Quot.sound]`).
