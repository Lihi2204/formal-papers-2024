# Graphcode: Learning from multiparameter persistent homology using graph neural networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical theory and algorithmic correctness results from *Graphcode: Learning from multiparameter persistent homology using graph neural networks* (`arXiv:2405.14302v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Graphcode: Learning from multiparameter persistent homology using graph neural networks*
- **Author(s)**: Michael Kerber, Florian Russold
- **Copyright**: Copyright © 2024 Michael Kerber, Florian Russold (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.14302 (`arXiv:2405.14302v1`); arXiv math.AT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every mathematical definition, proposition, worked example, and algorithmic correctness theorem in `arXiv:2405.14302v1` (Sections 2–4 and Appendices A, B, and D, together with the layered $\mathbb{R}^3$ embedding, additive persistence, and persistence-threshold relevance subgraph from Section 5 and Appendix B), stated on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Simplicial $\mathbb{Z}_2$-chain complexes, cycle/boundary spaces, homology quotients, consistent cycle bases, and single-inclusion diagonalization (Section 2, Appendix A).
- Finite simplicial filtrations, birth/death indices, barcode bases, simultaneous homology diagonalization, existence and barcode uniqueness, and the Figure 3 two-row example (Section 2).
- Simplicial inclusion graphcodes, bipartiteness, full stagewise homology map recovery, basis-dependence non-isomorphism, bifiltration layered graphcodes, $(b, d, i)$ embeddings in $\mathbb{R}^3$, additive persistence $d - b$, and persistence-threshold relevance subgraphs `relevantSubgraph` (Sections 3 and 5, Appendices B and D).
- Left-to-right $\mathbb{Z}_2$ boundary matrix reduction, reduced-pivot invariants, barcode-basis extraction, out-of-order batched reduction on $1$-critical bifiltrations, on-the-fly Graphcode edge tracking, and an end-to-end two-triangle verification (Section 4, Appendix B).
- General $1$- and $2$-parameter persistence module graphcodes, Gabriel existence and Krull–Remak–Schmidt barcode uniqueness, interval-module $\operatorname{Hom}$ overlap classification, weighted and $\mathbb{Z}_2$ graphcode reconstruction, and all Appendix D worked examples (Appendix D).

Sections 5–7 and Appendix C contain no mathematical theorems, lemmas, propositions, or corollaries: they describe the graph neural network architecture (GAT layers, slice-wise max-pooling, dense layers, and optional node feature engineering such as multiplicative persistence $d / b$), C++/Python software details, empirical dataset benchmarks (`TUDatasets`, synthetic shapes, random point processes, `Orbit5k`/`Orbit100k`), and concluding discussion. Likewise, the closing `Speed-ups` paragraph of Appendix B presents practical implementation heuristics (equidistant $s$-slice parameter sampling, persistence-threshold filtering via `relevantSubgraph`, and precomputing minimal presentations) rather than formal mathematical claims.

## Module Map

| Source section (`arXiv:2405.14302v1`) | Lean module | Main formalized topics |
| :--- | :--- | :--- |
| Section 2, Appendix A | [`SimplicialHomology.lean`](Papers/arxiv_2405_14302/SimplicialHomology.lean) | $\mathbb{Z}_2$-cycles/boundaries/homology (`ZModTwoHomology`), inclusion maps, consistent cycle bases (`IsConsistentCycleBasis`), single-inclusion diagonalization |
| Section 2, Figure 3 (left) | [`BarcodeBasis.lean`](Papers/arxiv_2405_14302/BarcodeBasis.lean) | `SimplicialFiltration`, `cycleBirthIndex`, `cycleDeathIndex`, `BarcodeBasis`, existence & uniqueness (`exists_barcodeBasis`, `BarcodeBasis.multiset_bar_eq`), Figure 3 examples & Definition 2.1 counterexample |
| Section 3, Figure 3 (right), Section 5 | [`SimplicialGraphcode.lean`](Papers/arxiv_2405_14302/SimplicialGraphcode.lean) | `simplicialInclusionGraphcode`, stagewise homology recovery (`zmodTwoHomologyMap_aliveHomologyBasis_eq_sum`), `fig3Graphcode_not_iso`, `SimplicialBifiltration`, `simplicialGraphcodeEmbedR3`, `relevantSubgraph`, bridge `BarcodeBasis.toModuleBarcodeBasis` |
| Section 4, Appendix B | [`MatrixReduction.lean`](Papers/arxiv_2405_14302/MatrixReduction.lean) | `reduceCols`, `reduceColTrace`, reducedness of added columns (`reducePrefixCols_colVec_eq_reduceCols_of_mem_trace`), `batchedReduced`, `batchedReduced_step_decomposition` |
| Section 4, Appendix B | [`BatchedReduction.lean`](Papers/arxiv_2405_14302/BatchedReduction.lean) | `RespectsFiltrationOrder`, `zmodTwoBoundaryMatrix`, `barcodeBasisOfReduceCols`, `IsOneCriticalBifiltration`, `barcodeBasisOfBatchedReduced`, `batchedReduced_cycleMap_repr_iff`, `twoTriOneCritBifiltration_bars_and_edges` |
| Appendix D | [`ModuleGraphcode.lean`](Papers/arxiv_2405_14302/ModuleGraphcode.lean) | `halfOpenIntervalModule`, `ModuleBarcodeBasis`, `exists_moduleBarcodeBasis`, `nonempty_iso_iff_persistenceDiagram_eq`, `homHalfOpenIntervalOverlapLinearEquiv`, `MorphGraphcode`, `TwoParamGraphcode`, `reconstructTwoParamModule_iso`, `reconstructTwoParamFromSimpleGraph_iso` |
| Appendix D | [`PersistenceExamples.lean`](Papers/arxiv_2405_14302/PersistenceExamples.lean) | Worked matrix example (`exampleD1Phi_morphismMatrix`), isomorphic-arrow non-invariance (`exampleD2_simpleGraph_not_iso`), `exampleD3PrintedM2_zmod2_not_iso_claimed`, `exampleD3PrintedM2_char_ne_two_iso`, `exampleD3Repaired_reconstruct_iso` |
| Umbrella module | [`../arxiv-2405.14302.lean`](Papers/arxiv_2405_14302/) | Re-exports all seven modules inside `Papers.arxiv_2405_14302` |

## Upstream Carrier & Library Foundations

Rather than rebuilding simplicial topology, interval modules, or quiver representation theory locally, the formalization builds directly on shared upstream definitions and theorems:

- `PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration`: `PreAbstractSimplicialComplex`, `Simplex`, `ZModTwoChain`, `zmodTwoBoundary`, `zmodTwoHomologyFunctor`, and `IsFaceMonotone`.
- `PaperLib.AlgebraicTopology.MultiparameterPersistence.IntervalModule`: `Set.IsPosetConnected`, `CategoryTheory.intervalModule`, `CategoryTheory.intervalModuleObjLinearEquiv`, and `CategoryTheory.isLocalRing_end_intervalModule`.
- `PaperLib.RepresentationTheory.Quiver.OrientedPath`: `TauCeti.OrientedPathQuiver.exists_iso_biproduct_intervalRep` (Gabriel's theorem on $A_n$ path quivers).
- `TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness`: `TauCeti.exists_equiv_iso_of_biproduct_iso_of_isLocalRing` (Krull–Remak–Schmidt uniqueness).
- `Mathlib.Combinatorics.SimpleGraph.{AdjMatrix,Bipartite,Maps}` and `Mathlib.CategoryTheory.Comma.Arrow`: bipartite simple graphs, graph isomorphisms, adjacency matrices, and arrow categories.

## Statement & Formalization Notes

Two minor statement discrepancies between the informal text of `arXiv:2405.14302v1` and its formalization are documented with compiling Lean counterexamples and repairs in [Formalization Notes](#formalization-notes):

1. In Definition `\label{def:barcode_basis}` (`Arxiv_Version_NeurIPS.tex`, lines 325–333), defining "dead at $\ell$" literally as the complement of "alive at $\ell$" includes cycles not yet born ($\ell < \mathrm{birth}(\alpha)$) as dead at $\ell$, which makes the Figure 3 lower-row basis $\{abcd, abd\}$ (and every basis of $Z_1(L_3)$) fail the condition at stage $1$; using $\mathrm{death}(\alpha) \le \ell$ (`HasDiedAt`) resolves this.
2. In Example `\label{exp:bimodules}` (`Arxiv_Version_NeurIPS.tex`, lines 1058–1087), over the section's standing coefficient field $\mathbb{Z}_2$ the middle slice $M_2$ has composite map $(1\;\;1)\binom{1}{1} = 2 \equiv 0 \pmod 2$ and therefore splits as $\mathbf{I}_{[1,3)} \oplus \mathbf{I}_{[2,4)}$ rather than the stated $\mathbf{I}_{[1,4)} \oplus \mathbf{I}_{[2,3)}$ (which holds when $\operatorname{char}(\Bbbk) \neq 2$).

## Formalization Notes

The following notes record two localized mathematical discrepancies observed when formalizing `arXiv:2405.14302v1` (*Graphcode: Learning from multiparameter persistent homology using graph neural networks*, `Arxiv_Version_NeurIPS.tex`). Each item includes a Lean counterexample satisfying all standing assumptions of the relevant section together with the repaired formal statement.

---

### 1. Definition `\label{def:barcode_basis}`: "Dead at $\ell$" vs. "Has died by $\ell$"

- **Source location (`arXiv:2405.14302v1`)**: `Arxiv_Version_NeurIPS.tex`, Section 2, lines 325–333, and Figure 3 caption, lines 340–342.
- **Discrepancy**: On lines 325–326, the text defines *alive* and *dead* as literal complements:
  > We say that $\alpha$ is *already born* at index $\ell$ if its birth index is at most $\ell$. We call $\alpha$ *alive* at $\ell$ if alpha is already born at $\ell$ and $\ell$ is strictly smaller than the death index of $\alpha$; otherwise we call it *dead* at $\ell$.
  Definition `\label{def:barcode_basis}` (lines 328–333) then requires that for every filtration stage $i$, the elements of a barcode basis $A$ of $Z_p(K)$ that are dead at $i$ form a basis of $B_p(K_i)$. Under the literal complement reading, $\neg(\mathrm{birth}(\alpha) \le i < \mathrm{death}(\alpha))$ holds whenever $i < \mathrm{birth}(\alpha)$ as well as when $\mathrm{death}(\alpha) \le i$. Consequently, any basis element born strictly after stage $i$ is classified as dead at $i$ and forced into $B_p(K_i) \subseteq Z_p(K_i)$, contradicting $i < \mathrm{birth}(\alpha)$. In particular, the Figure 3 lower-row filtration (where the basis $\{abcd, abd\}$ has bars $[1,3)$ and $[2,2)$, and $B_1(L_1) = 0$) admits no basis satisfying the literal-complement wording.
- **Lean counterexample**: [`Papers.arxiv_2405_14302.not_exists_literalDead_basis_fig3LowerFiltration`](Papers/arxiv_2405_14302/BarcodeBasis.lean#L853-L866) proves that no `ZMod 2`-basis of $Z_1(L_3)$ satisfies both stagewise span conditions under `IsLiteralDeadAt` (`¬ IsAliveAt`).
- **Repair**: Define `HasDiedAt` by $\mathrm{death}(\alpha) \le \ell$ (equivalently, $\alpha$ is already born at $\ell$ and not alive at $\ell$, proved in [`hasDiedAt_iff_born_and_not_alive`](Papers/arxiv_2405_14302/BarcodeBasis.lean#L146-L151)). Under `HasDiedAt`, `{abcd, abd}` forms a valid `BarcodeBasis` ([`fig3LowerFiltration_abcd_abd_barcodeBasis`](Papers/arxiv_2405_14302/BarcodeBasis.lean#L814-L816)), and general existence and uniqueness hold ([`exists_barcodeBasis`](Papers/arxiv_2405_14302/BarcodeBasis.lean#L308-L418), [`BarcodeBasis.multiset_bar_eq`](Papers/arxiv_2405_14302/BarcodeBasis.lean#L496-L501)).

---

### 2. Example `\label{exp:bimodules}`: Middle slice decomposition over $\mathbb{Z}_2$

- **Source location (`arXiv:2405.14302v1`)**: `Arxiv_Version_NeurIPS.tex`, Appendix D, lines 1030 and 1058–1087.
- **Discrepancy**: Line 1030 adopts the coefficient field $\Bbbk = \mathbb{Z}_2$ for unweighted graphcodes, and Example `\label{exp:bimodules}` displays the $3 \times 4$ persistence module whose middle horizontal slice $M_2$ has transition maps
  $$M_2\colon\quad \Bbbk \xrightarrow{\binom{1}{1}} \Bbbk^2 \xrightarrow{(1\;\;1)} \Bbbk \longrightarrow 0.$$
  Using $1$-based column indices $1,2,3,4$ (corresponding to $0$-based indices $0,1,2,3$ in `Fin 4` with endpoints in `Fin 5`), the text states that $M_2$ decomposes into intervals $[1,4)$ and $[2,3)$ (i.e., $0$-based $[0,3)$ and $[1,2)$), yielding $\mathcal{M}(\phi_1) = \binom{1}{1}$ as in Example `\label{exp:matrix}` and $\mathcal{M}(\phi_2) = (1\;\;1)$. Over any field with $\operatorname{char}(\Bbbk) \neq 2$ (such as $\mathbb{Q}$), the composite $(1\;\;1)\binom{1}{1} = 2$ is nonzero and $M_2 \cong \mathbf{I}_{[1,4)} \oplus \mathbf{I}_{[2,3)}$ holds as stated. Over $\Bbbk = \mathbb{Z}_2$, however, $(1\;\;1)\binom{1}{1} = 2 = 0$, so the rank from stage $1$ to stage $3$ vanishes and by Krull–Remak–Schmidt $M_2 \cong \mathbf{I}_{[1,3)} \oplus \mathbf{I}_{[2,4)}$ ($0$-based $[0,2)$ and $[1,3)$).
- **Lean counterexample**: In [`PersistenceExamples.lean`](Papers/arxiv_2405_14302/PersistenceExamples.lean), `exampleD3PrintedBimodule` formalizes the exact printed diagram over `CommRing k`:
  - [`exampleD3PrintedM2_zmod2_iso`](Papers/arxiv_2405_14302/PersistenceExamples.lean#L655-L659) proves over `ZMod 2` that the middle slice is isomorphic to `I_{[0, 2)} ⊞ I_{[1, 3)}`.
  - [`exampleD3PrintedM2_zmod2_not_iso_claimed`](Papers/arxiv_2405_14302/PersistenceExamples.lean#L669-L674) proves over `ZMod 2` that the middle slice is not isomorphic to `I_{[0, 3)} ⊞ I_{[1, 2)}` (`IsEmpty`).
  - [`exampleD3PrintedM2_char_ne_two_iso`](Papers/arxiv_2405_14302/PersistenceExamples.lean#L726-L735) confirms that over any field with `(2 : k) ≠ 0`, the printed diagram indeed splits as `I_{[0, 3)} ⊞ I_{[1, 2)}`.
- **Repair**: Replacing the middle slice maps $\binom{1}{1}$ and $(1\;\;1)$ with $N$ from Example `\label{exp:matrix}` ($\binom{1}{0}$ and $(1\;\;0)$) and setting $(\phi_2)_2 = (1\;\;1)$ gives the commutative $\mathbb{Z}_2$ persistence module [`exampleD3RepairedBimodule`](Papers/arxiv_2405_14302/PersistenceExamples.lean#L782-L783), which yields the intended diamond graphcode ([`exampleD3Repaired_simpleGraph_adj_iff`](Papers/arxiv_2405_14302/PersistenceExamples.lean#L839-L858)) and full graphcode reconstruction isomorphism ([`exampleD3Repaired_reconstruct_iso`](Papers/arxiv_2405_14302/PersistenceExamples.lean#L860-L864)).
