# A note on semi-transitivity of Mycielski graphs (`arXiv:2408.05066`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Sergey Kitaev and Artem Pyatkin, *"A note on semi-transitivity of Mycielski graphs"* (`arXiv:2408.05066`), verifying every compiled definition, theorem, conjecture resolution, remark, and Figure 1 example on arbitrary (possibly empty or infinite) vertex types **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no external axioms beyond the standard Lean axioms.

## Formalization Notes

None.

All compiled mathematical claims in Sergey Kitaev and Artem Pyatkin, *"A note on semi-transitivity of Mycielski graphs"* (`arXiv:2408.05066`, `main.tex`), hold as formalized under standard Lean axioms. (In `main.tex`, line 173 contains a minor prose typo omitting the word "no" before "ingoing (resp., outgoing) edges"; the formalization uses the standard `Digraph.IsSource` and `Digraph.IsSink` definitions matching the remainder of the paper.)

## Source & Attribution

- **Title**: *A note on semi-transitivity of Mycielski graphs*
- **Author(s)**: Sergey Kitaev, Artem Pyatkin
- **Copyright**: Copyright © 2024 Sergey Kitaev, Artem Pyatkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05066 (`arXiv:2408.05066v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

- `Papers/arxiv-2408.05066.lean`: top-level export module (`Papers.arxiv_2408_05066`).
- `Papers/arxiv-2408.05066/Defs.lean`: transitive, path-transitive, shortcut, shortcut-free, and semi-transitive digraphs (`IsTransitiveDigraph`, `IsPathTransitive`, `IsShortcut`, `IsShortcutFree`, `IsSemiTransitiveDigraph`) and simple graphs (`IsSemiTransitive`), including the `4`-vertex shortcut lower bound, equivalence of path-transitivity and shortcut-freeness on acyclic digraphs, and hereditary closure under induced embeddings.
- `Papers/arxiv-2408.05066/CutReversal.lean`: down-set and up-set cut reversal (`cutReverse`), preservation of semi-transitivity across down-set/up-set cuts, reachability down-sets (`reachDownSet`), and full proofs of the Kitaev–Sun source and sink theorems (`IsSemiTransitive.exists_isSource`, `IsSemiTransitive.exists_isSink`).
- `Papers/arxiv-2408.05066/Comparability.lean`: coloring orientations (`coloringToDigraph`), semi-transitivity of `2`-colorable and `3`-colorable graphs, comparability graphs (`IsComparability`) and strict/partial-order characterizations (`isComparability_tfae`), and the triangle-free comparability dichotomy (`IsComparability.isBipartite_iff_cliqueFree_three`).
- `Papers/arxiv-2408.05066/Mycielski.lean`: Mycielski (`mycielski`) and extended Mycielski (`extMycielski`) graphs on `V ⊕ V ⊕ Unit`, complete-graph coincidence (`extMycielski_top`), functorial induced embeddings and isomorphisms, triangle-freeness preservation (`cliqueFree_three_mycielski_iff`), explicit semi-transitive orientations for bipartite Mycielskians, and minimal induced odd-cycle extraction for arbitrary non-bipartite graphs (`exists_cycleGraph_odd_embedding_of_not_isBipartite`).
- `Papers/arxiv-2408.05066/OddCycleMycielski.lean`: red/blue shadow coloring (`IsRed`, `IsBlue`), Properties (1)–(3), pattern-parity induction, and the unified parametric non-semi-transitivity theorem (`not_isSemiTransitive_of_mycielski_cycleGraph_odd_le`) establishing non-semi-transitivity of both `μ(C_{2k+1})` and `μ'(C_{2k+1})` for all `k ≥ 1`.
- `Papers/arxiv-2408.05066/Main.lean`: main classification (`isSemiTransitive_mycielski_iff`), confirmation of Hameed's conjecture (`HameedConjecture`, `hameedConjecture`), extended Mycielski classification (`isSemiTransitive_extMycielski_iff`), comparability Mycielski theorem (`isSemiTransitive_mycielski_iff_of_isComparability`), Figure 1 (`grotzschGraph`, `extMycielskiCycleFive`), and non-vacuity and separation witnesses.

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2408_05066` |
|:--- |:--- |
| Section 1 (line 65): `3`-colorable and comparability graphs are semi-transitive | `colorable_isSemiTransitive_three`, `IsComparability`, `IsComparability.isSemiTransitive` |
| Section 1.1 (line 70): Mycielski graph $\mu(G)$ | `mycielski`, `mycielski_adj_*` |
| Figure 1 (lines 72–163): $\mu(C_5)$ and $\mu'(C_5)$ | `grotzschGraph`, `extMycielskiCycleFive`, `grotzschGraph_lt_extMycielskiCycleFive`, `grotzschGraph_cliqueFree_three`, `not_cliqueFree_three_extMycielskiCycleFive` |
| Section 1.1 (line 166): extended Mycielski graph $\mu'(G)$ and $\mu'(K_n) = \mu(K_n)$ | `extMycielski`, `mycielski_le_extMycielski`, `extMycielski_top`, `mycielski_eq_extMycielski_iff` |
| Section 1.1 (lines 170–171): semi-transitive orientation, shortcut ($\ge 4$ vertices), shortcut-free equivalence | `IsPathTransitive`, `IsSemiTransitiveDigraph`, `IsShortcut`, `IsShortcutFree`, `IsShortcut.four_le_card`, `isSemiTransitiveDigraph_iff_isAcyclic_and_isShortcutFree`, `IsSemiTransitive` |
| Theorem 1 (`[KS]`, lines 176–177): source/sink orientation theorem | `IsSemiTransitive.exists_isSource`, `IsSemiTransitive.exists_isSink` |
| Theorem 2 (`[Hameed]`, line 183): $\mu'(G)$ semi-transitive iff $G$ bipartite | `isSemiTransitive_extMycielski_iff` |
| Theorem 3 (`[Hameed]`, line 187): $\mu(G)$ semi-transitive iff $G$ bipartite for comparability $G$ | `isSemiTransitive_mycielski_iff_of_isComparability`, `isSemiTransitive_mycielski_iff_cliqueFree_three_of_isComparability` |
| Conjecture 1 (`[Hameed]`, line 190): $\mu(G)$ semi-transitive iff $G$ bipartite | `HameedConjecture`, `hameedConjecture` |
| Theorem 4 (lines 198–222): $\mu(C_{2k+1})$ non-semi-transitive ($k \ge 1$) | `IsRed`, `IsBlue`, `isRed_or_isBlue_of_isSource`, `adj_of_isBlue_of_isRed`, `isBlue_and_isRed_of_adj_adj`, `even_of_isRed_interval`, `even_of_isBlue_interval`, `not_isSemiTransitive_mycielski_cycleGraph_odd` |
| Remark 5 (lines 224–226): same proof for $\mu'(C_{2k+1})$ | `not_isSemiTransitive_of_mycielski_cycleGraph_odd_le`, `not_isSemiTransitive_extMycielski_cycleGraph_odd` |
| Theorem 6 (lines 230–235): $\mu(G)$ semi-transitive iff $G$ bipartite | `isSemiTransitive_mycielski_iff`, `exists_cycleGraph_odd_embedding_of_not_isBipartite`, `isBipartite_exists_concrete_isSemiTransitive_mycielski` |
