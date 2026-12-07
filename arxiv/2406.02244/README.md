# On the characterization of chordal graphs using Horn hypergeometric series

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dipnit Biswas, Irfan Habib, and R. Venkatesh,
*On the characterization of chordal graphs using Horn hypergeometric series*
(`arXiv:2406.02244v2`, published in *Research in Number Theory*, 2025,
DOI: https://doi.org/10.1007/s40993-024-00612-8).

## Scope & Overview

All definitions, propositions, theorems, and corollaries from
`main.tex` (`arXiv:2406.02244v2`) are formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with
first-principles proofs of the two cited external pillars:

- **Read's (1981) cycle multi-coloring formula**, proved via inclusion and disjointness
  matrices on the Johnson scheme (`Papers.arxiv_2406_02244.card_multiColoring_cycleGraph_eq_eval_readCyclePoly`).
- **Radchenko and Rodriguez Villegas's (2021) Proposition 6.3** (non-hypergeometricity of
  the cycle diagonal sequence for $n \ge 4$), proved via a trigonometric integral
  representation, Jensen's inequality on $\log \circ \cos$, exact $a$-th root asymptotics
  $(2 + 2\cos(\pi/n))^n$, $\mathbb{Q}$-linear transfer from arbitrary characteristic-zero
  fields, and cyclotomic Galois irrationality (`Papers.arxiv_2406_02244.not_exists_ratFun_cycleDiagSum`).

All five headline results of `arXiv:2406.02244v2` are proved unconditionally:

- **Theorem 1** (chordal graph characterization via Horn hypergeometricity):
  `Papers.arxiv_2406_02244.mainthm_finite` and `Papers.arxiv_2406_02244.mainthm_chordal`
  (with direct equivalences `Papers.arxiv_2406_02244.isChordal_iff_isHornHypergeometric_neg_one`,
  `Papers.arxiv_2406_02244.isChordal_iff_forall_isHornHypergeometric`, and
  `Papers.arxiv_2406_02244.isPEOGraph_iff_isHornHypergeometric_neg_one_of_finite`).
- **Theorem 2** (generating-function identity for $I(\mathcal{G}, \mathbf{x})^q$):
  `Papers.arxiv_2406_02244.coeff_mvIndepSeriesPow_eq_generalizedChromaticPoly` and
  `Papers.arxiv_2406_02244.mvIndepSeriesPow_intCast`.
- **Theorem 3** (explicit generalized chromatic polynomial for PEO-graphs):
  `Papers.arxiv_2406_02244.eval_map_generalizedChromaticPoly_neg_of_isPEOOrdering` and
  `Papers.arxiv_2406_02244.card_multiColoring_of_isPEOOrdering`.
- **Corollary 1** (explicit formula and Horn hypergeometricity of $I(\mathcal{G}, \mathbf{x})^{-q}$
  for chordal / PEO-graphs):
  `Papers.arxiv_2406_02244.coeff_mvIndepSeriesPow_neg_of_isPEOOrdering`,
  `Papers.arxiv_2406_02244.isChordal_imp_isHornHypergeometricSubset`, and
  `Papers.arxiv_2406_02244.isPEOGraph_imp_isHornHypergeometric`.
- **Theorem 4** (Read's cycle formula, with the upper summation limit repaired from $n$ to
  $\min_i m_i$ as noted below):
  `Papers.arxiv_2406_02244.readCyclePoly`,
  `Papers.arxiv_2406_02244.generalizedChromaticPoly_cycleGraph`, and
  `Papers.arxiv_2406_02244.coeff_mvIndepSeriesPow_cycleGraph_neg`.

## Formalization Notes

1. **Upper summation limit in Read's cycle formula (Theorem 4, Theorem 5, and Corollary 3 in
   `arXiv:2406.02244v2`)**:
   In `main.tex` (`arXiv:2406.02244v2`), the displayed formula for $\pi_{C_n}^{\mathbf{m}}(q)$
   and $I(C_n, \mathbf{x})^{-q}[\mathbf{x}^{\mathbf{m}}]$ writes the summation range as
   $\sum_{k=0}^{n}$ rather than $\sum_{k=0}^{\min_i m_i}$. Whenever $\min_i m_i > n$,
   truncating at $k = n$ omits nonzero terms; for example, on $C_4$ with
   $\mathbf{m} = (5, 5, 5, 5)$ and $q = 1$, truncating at $k = 4$ misses the $k = 5$ term
   (value $-2 \ne 0$), as verified in
   `Papers.arxiv_2406_02244.erratum_keyresultcycle_upper_limit_counterexample`.
   The formalization repairs the upper summation bound to
   $\min_i m_i$ (`Papers.arxiv_2406_02244.minMultiplicity`) in
   `Papers.arxiv_2406_02244.readCyclePoly`,
   `Papers.arxiv_2406_02244.generalizedChromaticPoly_cycleGraph`, and
   `Papers.arxiv_2406_02244.coeff_mvIndepSeriesPow_cycleGraph_neg`, while the diagonal
   specialization at $q = 1$ in Corollary 3 holds verbatim as stated
   (`Papers.arxiv_2406_02244.coeff_mvIndepSeriesPow_cycleGraph_neg_one_diag`).
2. **Generalizations to arbitrary characteristic-zero fields, exponents, and infinite chordal graphs**:
   While `arXiv:2406.02244v2` is formulated for finite simple graphs over $\mathbb{Q}$ with
   integer exponents $q \in \mathbb{Z}$ (or $q \ge 1$), the formalized theorems hold over any
   characteristic-zero field $F$ and for all exponents $q \in F$ (respectively $q \notin -\mathbb{N}$),
   and `Papers.arxiv_2406_02244.mainthm_chordal` extends Theorem 1 from finite simple graphs
   to arbitrary (in particular countably infinite) chordal graphs. For infinite graphs,
   chordality is strictly weaker than admitting a perfect elimination ordering whose earlier
   neighbors form a finite clique: `Papers.arxiv_2406_02244.kInftySubEdge` ($K_\infty - e$ on
   $\mathbb{N}$) is chordal (`Papers.arxiv_2406_02244.kInftySubEdge_isChordal`) and its
   inverse independence series is Horn hypergeometric for all $q \notin -\mathbb{N}$
   (`Papers.arxiv_2406_02244.kInftySubEdge_isHornHypergeometricSubset`), yet it is not a
   PEO-graph (`Papers.arxiv_2406_02244.kInftySubEdge_not_isPEOGraph`). This explains why the
   PEO formulation (`Papers.arxiv_2406_02244.mainthm_finite`) requires finiteness, whereas the
   chordal characterization (`Papers.arxiv_2406_02244.mainthm_chordal`) holds without
   finiteness assumptions.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2406_02244.lean` | Umbrella re-exporting all six leaf modules |
| `Papers/arxiv_2406_02244/Defs.lean` | Core definitions (`mvIndepSeries`, `mvIndepSeriesAlt`, `uniIndepSeries`, `mvIndepSeriesPow`, `IsHornHypergeometric`, `IsHornHypergeometricSubset`, `MultiColoring`, `IndepPartition`, `generalizedChromaticPoly`, `cliqueBlowup`, `IsPEOOrdering`, `IsPEOGraph`, `infPathGraph`, `infStarGraph`, `kInftySubEdge`) |
| `Papers/arxiv_2406_02244/ChromaticAndGenerating.lean` | Path and cycle independence series and recursions, Proposition 1 (ordered independent-set partitions), Proposition 2 (clique blowup), Theorems 2 and 7 (generating-function identities for $I(\mathcal{G}, \mathbf{x})^q$ and $I(\mathcal{G}, -\mathbf{x})^q$), hereditary embedding pushforward |
| `Papers/arxiv_2406_02244/PEOGraphs.lean` | Proposition 3 (finite chordal $\iff$ PEO), Theorems 3 and 6 and Corollaries 1 and 2 (PEO chromatic polynomial and series formulas), explicit formulas for paths, stars, and complete graphs, forward theorem `isChordal_imp_isHornHypergeometricSubset` |
| `Papers/arxiv_2406_02244/CycleFormula.lean` | Johnson-scheme linear-algebra proof of Read's (1981) multi-coloring formula for $C_n$ (Theorems 4 and 5), falling-factorial evaluation at $-q$, exact diagonal formula at $q = -1$, and `erratum_keyresultcycle_upper_limit_counterexample` |
| `Papers/arxiv_2406_02244/CycleNonHypergeometric.lean` | Complete proof of Radchenko–Villegas Proposition 6.3 (`not_exists_ratFun_cycleDiagSum`) via integral representation, Jensen bound, exact root limit, and cyclotomic irrationality |
| `Papers/arxiv_2406_02244/MainTheorem.lean` | Corollary 3 (repaired cycle formula and diagonal evaluation), `cycleGraph_not_isHornHypergeometric`, `isChordal_of_isHornHypergeometric_neg_one`, Main Theorems (`mainthm_chordal`, `mainthm_finite`), infinite chordal vs. PEO comparison (`kInftySubEdge`), and `standing_hypotheses_nonvacuous` |

## Source & Attribution

- **Title**: *On the characterization of chordal graphs using Horn hypergeometric series*
- **Author(s)**: Dipnit Biswas, Irfan Habib, R. Venkatesh
- **Copyright**: Copyright © 2025 Dipnit Biswas, Irfan Habib, R. Venkatesh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.02244 (`arXiv:2406.02244v2`); DOI: https://doi.org/10.1007/s40993-024-00612-8; Research in Number Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
