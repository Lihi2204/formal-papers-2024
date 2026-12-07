# Formalization of *Enumerating Diagonalizable Matrices over $\mathbb{Z}_{p^k}$* (`arXiv:2412.11358v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records verified mathematical discrepancies found in the compiled text of
Catherine Falvey, Heewon Hah, William Sheppard, Brian Sittinger, and Rico Vicente,
*Enumerating Diagonalizable Matrices over $\mathbb{Z}_{p^k}$* (`arXiv:2412.11358v1`),
together with formal counterexamples and amended statements proved under standard Lean axioms.

## Source & Attribution

- **Title**: *Enumerating Diagonalizable Matrices over $\mathbb{Z}_{p^k}$*
- **Author(s)**: Catherine Falvey, Heewon Hah, William Sheppard, Brian Sittinger, Rico Vicente
- **Copyright**: Copyright © 2024 Catherine Falvey, Heewon Hah, William Sheppard, Brian Sittinger, Rico Vicente (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.11358 (`arXiv:2412.11358v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository provides a Lean 4 formalization of `arXiv:2412.11358v1`, verifying all theorems,
propositions, lemmas, definitions, and concrete examples in the paper under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

In Section 7, Tables 1–3 give the similarity-class counts $t(T)$ and centralizer orders $c(T)$
for all twelve canonical $4 \times 4$ diagonal matrix types over $\mathbb{Z}_{p^k}$, matching
the source paper (which omits writing out the summed closed formula for
$|\mathrm{Diag}_4(\mathbb{Z}_{p^k})|$ explicitly).

Verified mathematical discrepancies in `arXiv:2412.11358v1`, together with formal counterexamples
and amended theorems, are documented in `## Formalization Notes`.

## Module Map

### Shared Foundation
* [`PaperLib.LinearAlgebra.Matrix.LocalSimilarity`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/LocalSimilarity.lean):
  diagonal similarity uniqueness over local commutative rings, $M_2(\mathbb{Z}_6)$ sharpness
  witness, orbit-stabilizer counting for matrix similarity classes and $\mathrm{GL}_n$ centralizers,
  entrywise reduction mod $p$ on $\mathrm{GL}_n(\mathbb{Z}_{p^k})$, and the exact order
  $|\mathrm{GL}_n(\mathbb{Z}_{p^k})|$.

### Paper Modules (`Papers.arxiv_2412_11358`)
* [`Papers/arxiv_2412_11358.lean`](Papers/arxiv_2412_11358/): root import module exporting all
  paper formalization leaves.
* [`DiagonalCentralizer.lean`](Papers/arxiv_2412_11358/DiagonalCentralizer.lean) (Sections 1–3): `diagMatSet`,
  `diagMatFinset`, diagonal uniqueness over $\mathbb{Z}_{p^k}$, truncated $p$-adic valuation
  `pVal`, centralizer order formulas (`card_centralizerGL_diagonal_block`,
  `card_centralizerGL_diagonal_sym`), matrix types `MatrixType`, enumeration sums, the
  $M_3(\mathbb{Z}_8)$ example, and the `SameTypeLiteral` witness.
* [`ValuationGraph.lean`](Papers/arxiv_2412_11358/ValuationGraph.lean) (Subsections 5.1–5.2): `ValuationGraph`, ultrametric
  inequality, `card_distinctWeights_le`, `thresholdGraph`, permissible spanning trees and
  reconstruction, linked cells, `WeightedAut`, and `card_isoClassCount_eq_linked_prod`.
* [`Multiplicity.lean`](Papers/arxiv_2412_11358/Multiplicity.lean) (Subsections 5.1–5.2): automorphism-index identities,
  linked-cell realizability criterion (`nonempty_valuationRealizations_iff`,
  `nonempty_valuationRealizations_of_card_le_prime`), `MultiplicityAut`, repaired multiplicity
  formulas (`card_typeClassCount_eq_relIndex_mul`, `sum_typeClassCount_image_eq_index_mul`), the
  $M_6(\mathbb{Z}_{27})$ example, and the Subsection 5.1 and Proposition 5.3 counterexamples.
* [`ValuationGraphClasses.lean`](Papers/arxiv_2412_11358/ValuationGraphClasses.lean) (Sections 6–7, 9):
  `SameValuationGraphClass`, `ValuationGraphClass`, rank normalization, finiteness
  `valuationGraphClassCount`, degree-weight multiset invariant `vertexWeightMultiset`, canonical
  representatives `repThree`, `repFour`, `repFive`, and injectivity of their invariants.
* [`ValuationGraphClassCounts.lean`](Papers/arxiv_2412_11358/ValuationGraphClassCounts.lean) (Sections 6–7, 9): ultrametric
  block decomposition and exact valuation graph equivalence class counts $a_2 = 1$ (with disproof
  $a_2 \neq 3$), $a_3 = 2$, $a_4 = 6$, and $a_5 = 20$.
* [`TwoByTwo.lean`](Papers/arxiv_2412_11358/TwoByTwo.lean) (Section 4): classification of $2 \times 2$ types,
  `card_diagMatFinset_two_eq` (Theorem 4.1), `card_diagMatFinset_two_zmod_prime`, and
  `sectionFour_remark_erratum_zmod_two`.
* [`ThreeByThree.lean`](Papers/arxiv_2412_11358/ThreeByThree.lean) (Section 6): classification of $3 \times 3$ types,
  `not_equilateral_zmod_two_pow`, and `card_diagMatFinset_three_eq` (Theorem 6.1).
* [`FourByFour.lean`](Papers/arxiv_2412_11358/FourByFour.lean) (Section 7): all twelve $4 \times 4$ types across Tables 1–3
  with their `typeClassCount` and `typeCentralizerCard` evaluations, relative-index calculations for
  $g_2$ and $g_3$, and `tableTwo_erratum_zmod_nine`.
* [`FourByFourClassification.lean`](Papers/arxiv_2412_11358/FourByFourClassification.lean) (Section 7): exhaustive
  classification `matrixType_four_cases` of every $4 \times 4$ diagonal matrix type over
  $\mathbb{Z}_{p^k}$ into the twelve canonical families.
* [`FourByFourEnum.lean`](Papers/arxiv_2412_11358/FourByFourEnum.lean) (Section 7): pairwise disjointness
  (`matrixType_four_disjoint_gt_three`, `matrixType_four_disjoint_three`,
  `matrixType_four_disjoint_two`) and exact union decompositions
  (`matrixType_four_eq_union_gt_three`, `matrixType_four_eq_union_three`,
  `matrixType_four_eq_union_two`, `matrixType_four_eq_union`) of `MatrixType 4 p k`.
* [`Asymptotics.lean`](Papers/arxiv_2412_11358/Asymptotics.lean) (Sections 8–9): `diagProportion`, convergence to $1/n!$ as
  $p \to \infty$ (`diagProportion_tendsto_inv_factorial`,
  `diagProportion_tendsto_inv_factorial_eps`), and Section 9 non-unique / non-existent Jordan
  canonical form witnesses over $\mathbb{Z}_4$ and $\mathbb{Z}_{p^2}$.

## 1. Section 3 (lines 262–271 and 280): Missing multiplicity preservation in "same type"

* **Source statement**: Section 3 (`arXiv:2412.11358v1`, lines 262–271 and line 280) defines two
  diagonal matrices $D, D'$ as having the same type when they have the same multiset of eigenvalue
  multiplicities and a permutation $\sigma$ (written $\sigma \in S_n$ at line 269 rather than
  $\sigma \in S_g$) preserving pairwise $p$-adic valuations $l_{ij} = l'_{\sigma(i)\sigma(j)}$,
  without requiring $m_i = m'_{\sigma(i)}$.
* **Issue**: Permuting eigenvalues without preserving their multiplicities can alter the centralizer
  order $|\mathcal{C}(D)|$ in $\mathrm{GL}_n(\mathbb{Z}_{p^k})$, so centralizer order is not
  invariant under the literal definition.
* **Formal counterexample**: In [`DiagonalCentralizer.lean`](Papers/arxiv_2412_11358/DiagonalCentralizer.lean),
  `SameTypeLiteral` formalizes the literal condition and `sameTypeLiteral_not_centralizer_invariant`
  shows that in $M_4(\mathbb{Z}_9)$, $D = \mathrm{diag}(0, 0, 3, 1)$ and
  $D' = \mathrm{diag}(0, 0, 1, 4)$ satisfy `SameTypeLiteral 3 2 3`, yet
  `Nat.card (Matrix.centralizerGL D) = 11337408` while
  `Nat.card (Matrix.centralizerGL D') = 1259712`.
* **Repaired formalization**: `HasSameType` in [`DiagonalCentralizer.lean`](Papers/arxiv_2412_11358/DiagonalCentralizer.lean)
  includes multiplicity preservation (`m_i = m'_{\sigma(i)}`), under which
  `card_centralizerGL_eq_of_hasSameType` holds.

## 2. Section 4 Remark (line 333): $k = 1$ reduction of Theorem 4.1

* **Source statement**: The Section 4 Remark (`arXiv:2412.11358v1`, line 333) writes that Theorem
  4.1 at $k = 1$ simplifies to $(p^4 - p^2 + p)/2$.
* **Issue**: Evaluating the formula of Theorem 4.1 at $k = 1$ gives
  $p + \frac{p^2(p^2 - 1)(p^3 - 1)}{2(p^3 - 1)} = \frac{p^4 - p^2 + 2p}{2}$.
* **Formal counterexample**: In [`TwoByTwo.lean`](Papers/arxiv_2412_11358/TwoByTwo.lean),
  `sectionFour_remark_erratum_zmod_two` proves `(diagMatFinset 2 (ZMod 2)).card = 8`, whereas
  $((2 : \mathbb{Q})^4 - (2 : \mathbb{Q})^2 + 2) / 2 = 7$.
* **Repaired formalization**: `card_diagMatFinset_two_zmod_prime` in [`TwoByTwo.lean`](Papers/arxiv_2412_11358/TwoByTwo.lean)
  establishes $| \mathrm{Diag}_2(\mathbb{Z}_p) | = (p^4 - p^2 + 2p)/2$ for every prime $p$.

## 3. Subsection 5.1 (line 436): Realizability of valuation graphs

* **Source statement**: Subsection 5.1 (`arXiv:2412.11358v1`, line 436) states that every
  valuation graph on $g$ vertices with at most $g - 1$ distinct edge weights and all edge weights
  at most $k - 1$ corresponds to diagonal matrices in $M_n(\mathbb{Z}_{p^k})$.
* **Issue**: Realizability over $\mathbb{Z}_{p^k}$ additionally requires every linked cell $L$ of a
  permissible spanning tree to satisfy $|L| < p$ (which holds automatically whenever $g \le p$, but
  can fail when $g > p$).
* **Formal counterexample**: In [`Multiplicity.lean`](Papers/arxiv_2412_11358/Multiplicity.lean),
  `valuationGraph_realization_erratum_zmod_four` constructs the all-zero valuation graph $G_0$ on
  $3$ vertices ($p = 2, k = 2$), verifies all off-diagonal weights are $< 2$ and
  `(distinctWeights G₀).card ≤ 3 - 1`, and proves `IsEmpty (ValuationRealizations G₀ 2 2)` and
  `isoClassCount G₀ 2 2 = 0` (via `tree3`, which has a linked cell of cardinality $2 = p$).
* **Repaired formalization**: `nonempty_valuationRealizations_iff` and
  `nonempty_valuationRealizations_of_card_le_prime` in [`Multiplicity.lean`](Papers/arxiv_2412_11358/Multiplicity.lean).

## 4. Subsection 5.2 (line 467): Threshold subgraph inequality direction

* **Source statement**: In the proof of Proposition 5.2 (`arXiv:2412.11358v1`, line 467), the
  threshold subgraph $G_{a_i}$ is defined by retaining edges of weight *at most* $a_i$.
* **Issue**: The ultrametric inequality makes connected components of the graph with edges of weight
  *at least* $a_i$ complete, giving the decreasing chain $G_{a_1} \supseteq G_{a_2}$ for
  $a_1 < a_2$. Retaining weights at most $a_i$ reverses the containment and destroys completeness
  of connected components.
* **Formal counterexample**: In [`ValuationGraph.lean`](Papers/arxiv_2412_11358/ValuationGraph.lean),
  `ValuationGraph.thresholdGraphWrong` models the literal "at most $a$" graph and
  `thresholdGraphWrong_erratum_witness` shows on $\mathrm{diag}(0, 1, 3)$ over $\mathbb{Z}_9$ that
  `G.thresholdGraphWrong 0 < G.thresholdGraphWrong 1`, all vertices are reachable in
  `G.thresholdGraphWrong 0`, yet `¬ (G.thresholdGraphWrong 0).Adj 0 2`.
* **Repaired formalization**: `ValuationGraph.thresholdGraph` (weights $\ge a$) and
  `ValuationGraph.thresholdGraph_clique_of_reachable` in
  [`ValuationGraph.lean`](Papers/arxiv_2412_11358/ValuationGraph.lean).

## 5. Subsection 5.2, Proposition 5.3 (lines 661–666): Multinomial factor

* **Source statement**: Proposition 5.3 (`arXiv:2412.11358v1`, lines 661–666) states that for a
  diagonal matrix with distinct-eigenvalue valuation graph $G'$ on $g$ vertices and multiplicity
  counts $n_1, \dots, n_g$, the number of similarity classes of its type equals
  $\frac{g!}{n_1!\cdots n_g!} t(G') = [S_g : S_m] t(G')$.
* **Issue**: For a single matrix type $T$, the multiplicity multiplier is the relative index
  $[\mathrm{Aut}(G') : \mathrm{Aut}(G') \cap S_m]$, not $[S_g : S_m]$. The multinomial factor
  $[S_g : S_m]$ applies when $\mathrm{Aut}(G') = S_g$, or after summing over all distinct types
  obtained by permuting the multiplicities across the vertices of $G'$.
* **Formal counterexample**: In [`Multiplicity.lean`](Papers/arxiv_2412_11358/Multiplicity.lean),
  `thm_multiple_erratum_zmod_nine` verifies on $\mathrm{diag}(0, 0, 1, 3)$ over $\mathbb{Z}_9$
  (`lam = ![0, 1, 3]`, `m = ![2, 1, 1]`) that `isoClassCount G 3 2 = 54`,
  `(MultiplicityAut m).relIndex (WeightedAut G) = 2`, `(MultiplicityAut m).index = 3`, and
  `typeClassCount 4 3 2 (typeOfSym (multSym m lam)) = 108 ≠ 3 * 54 = 162`.
* **Repaired formalization**: `card_typeClassCount_eq_relIndex_mul`,
  `card_typeClassCount_eq_index_mul_of_weightedAut_eq_top`, and `sum_typeClassCount_image_eq_index_mul`
  in [`Multiplicity.lean`](Papers/arxiv_2412_11358/Multiplicity.lean).

## 6. Section 7, Table 2 rows 2–3 (lines 852–871): $4 \times 4$ types $g_2$ and $g_3$

* **Source statement**: In Section 7, Table 2 rows 2–3 (`arXiv:2412.11358v1`, lines 852–871),
  Proposition 5.3 is applied to list $t(T) = \frac{3}{2} p^k \phi(p^{k-i}) \phi(p^{k-j})$ for
  both isosceles $(2, 1, 1)$ types $g_2(i, j)$ and $g_3(i, j)$ ($i < j < k$).
* **Issue**: Since $|\mathrm{Aut}(G')| = 2$ for the underlying 3-vertex valuation graph, with
  $|\mathrm{Aut}(G') \cap S_m| = 1$ for $g_2$ and $|\mathrm{Aut}(G') \cap S_m| = 2$ for $g_3$,
  the individual counts are $t(g_2) = p^k \phi(p^{k-i}) \phi(p^{k-j})$ and
  $t(g_3) = \frac{1}{2} p^k \phi(p^{k-i}) \phi(p^{k-j})$ (whose sum is the reported
  $\frac{3}{2} p^k \phi(p^{k-i}) \phi(p^{k-j})$).
* **Formal counterexample**: In [`FourByFour.lean`](Papers/arxiv_2412_11358/FourByFour.lean),
  `tableTwo_erratum_zmod_nine` verifies for $p = 3, k = 2, i = 0, j = 1$ in $M_4(\mathbb{Z}_9)$
  that the literal formula gives `162`, whereas `typeClassCount 4 3 2 (typeFourGTwo 3 2 0 1) = 108`
  and `typeClassCount 4 3 2 (typeFourGThree 3 2 0 1) = 54`.
* **Repaired formalization**: `typeFourGTwo_aut_relIndex`, `typeClassCount_typeFourGTwo`,
  `typeFourGThree_aut_relIndex`, and `typeClassCount_typeFourGThree` in
  [`FourByFour.lean`](Papers/arxiv_2412_11358/FourByFour.lean).

## 7. Section 9 (line 1005): Valuation graph class count $a_2 = 3$

* **Source statement**: Section 9 (`arXiv:2412.11358v1`, line 1005) writes "We have seen that
  $a_2 = 3$ and $a_4 = 6$, and it turns out that $a_5 = 20$."
* **Issue**: For $n = 2$, a valuation graph on $2$ vertices has only a single edge, so disregarding
  the numerical value of that weight leaves only $a_2 = 1$ equivalence class (while $a_3 = 2$,
  $a_4 = 6$, and $a_5 = 20$).
* **Formal counterexample**: In [`ValuationGraphClassCounts.lean`](Papers/arxiv_2412_11358/ValuationGraphClassCounts.lean),
  `valuationGraphClassCount_two_ne_three` proves `valuationGraphClassCount 2 ≠ 3`.
* **Repaired formalization**: `valuationGraphClassCount_two` ($a_2 = 1$),
  `valuationGraphClassCount_three` ($a_3 = 2$), `valuationGraphClassCount_four` ($a_4 = 6$), and
  `valuationGraphClassCount_five` ($a_5 = 20$) in
  [`ValuationGraphClassCounts.lean`](Papers/arxiv_2412_11358/ValuationGraphClassCounts.lean).
