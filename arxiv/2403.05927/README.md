# Formalization of `arXiv:2403.05927`: Bootstrap Percolation on the Hamming Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Bootstrap percolation on the Hamming graphs*
- **Author(s)**: Meysam Miralaei, Ali Mohammadian, Behruz Tayfeh-Rezaie
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2403.05927 (`arXiv:2403.05927v1`); DOI: https://doi.org/10.1016/j.disc.2025.114713; Discrete Mathematics
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers 100% of the compiled mathematical definitions, observations,
lemmas, propositions, theorems, and remarks in `main.tex`
(`arXiv:2403.05927`, DOI `10.1016/j.disc.2025.114713`), verified in Lean 4 under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s
and no external axioms or megatheorems.

For the asymptotic bound $m(K_n^d, r) = (1 + o(1))\frac{d^{r-1}}{r!}$ as $d \to \infty$,
the required covering family of $r$-subsets covering all $(r - 1)$-subsets of
$\llbracket d \rrbracket$ of size at most $\frac{1}{r}\binom{d}{r-1} + 2\binom{d}{r-2}$
is constructed directly via zero-sum $r$-subsets in $\mathbb{Z}/d\mathbb{Z}$, making the
entire formalization unconditional under standard Lean axioms.

## Module Map

### Paper Formalization (`Papers/arxiv_2403_05927/`)

- `Papers/arxiv_2403_05927.lean`: root re-export module for `Papers.arxiv_2403_05927`.
- `Papers/arxiv_2403_05927/BinomialIdentities.lean`: chained binomial products
  (`chainBinom`), nested cube/simplex sums (`iteratedSumIcc`, `simplexSum`,
  `simplexSumNat`), the iterated Chu--Vandermonde identity (Proposition 3.5),
  and the weighted and tail binomial sums (Lemma 3.6, Equations (11) and (12)).
- `Papers/arxiv_2403_05927/AlgebraicMethod.lean`: the polynomial recognition space
  $W_c(G, r)$ (`hhSubmodule`, Definition 2.2), the Vandermonde/Lagrange zero-sum lemma
  (Proposition 2.4), and the proof of the Hambardzumyan--Hatami--Qian bound
  $m_e(G, r) \ge \dim W_c(G, r)$ (Theorem 2.3) from the Balogh--Bollobás--Morris--Riordan
  linear-algebra lower bound (Theorem 2.1).
- `Papers/arxiv_2403_05927/UpperRecurrence.lean`: the gap parameters $f$ and $g$, the
  box-product decomposition $K_n^{d+1} \simeq_g K_n^d \square K_n$, and the inductive
  upper-bound recurrence for $m_e(K_n^d, r)$ (Lemma 3.1, Equation (3)).
- `Papers/arxiv_2403_05927/ColoringExtension.lean`: the inductive proper edge-coloring
  extension $\widehat{c}$ on $K_n^{d-1} \square K_n$ (Lemma 3.2, Equation (4)), the dimension
  lower bound for $W_{\widehat{c}}(K_n^d, r)$, and equality realization
  $m_e(K_n^d, r) = \dim W_{c_{n,d}}(K_n^d, r)$ (Theorem 3.3, Equation (8)).
- `Papers/arxiv_2403_05927/BoundaryFormula.lean`: the saturated-degree formula for
  $r \ge (n - 1)d$ and the closed-form formula in the boundary range
  $(n - 1)(d - 1) \le r \le (n - 1)d$ (Lemma 3.4, Equation (9)).
- `Papers/arxiv_2403_05927/ExactFormula.lean`: the auxiliary recurrence $a_n(s, t)$
  (`recA`, Equation (19)), Equations (20), (21), and (22), the exact explicit nested-sum
  formula for $m_e(K_n^d, r)$ for $0 \le r \le (n - 1)d$ (Theorem 1.1, restated in Section 3
  as Equation (18)), and Remark 3.7 (the $n = 2$ hypercube specialization $Q_d$).
- `Papers/arxiv_2403_05927/Asymptotics.lean`: the elementary $\mathbb{Z}/d\mathbb{Z}$
  covering-design bound, the percolating vertex-set construction $U \cup W$, and the
  asymptotic formula $m(K_n^d, r) = (1 + o(1)) \frac{d^{r-1}}{r!}$ (Theorem 1.2).

### Reusable Graph Prerequisites (`PaperLib/Combinatorics/`)

- `PaperLib/Combinatorics/EdgeColoring/Vizing.lean`: proper edge colorings for
  `SimpleGraph.EdgeLabeling` (`SimpleGraph.IsProperEdgeColoring`, reused upstream).
- `PaperLib/Combinatorics/SimpleGraph/NeighborBootstrap.lean`: $r$-neighbor bootstrap
  percolation and `SimpleGraph.neighborBootstrapNumber` ($m(G, r)$).
- `PaperLib/Combinatorics/SimpleGraph/WeakSaturation.lean`: $H$-graph bootstrap
  percolation, `SimpleGraph.weakSaturationNumber` ($\mathrm{wsat}(G, H)$), and the
  Balogh--Bollobás--Morris--Riordan linear-algebra lower bound (Theorem 2.1).
- `PaperLib/Combinatorics/SimpleGraph/EdgeBootstrap.lean`: $r$-edge bootstrap percolation
  `SimpleGraph.edgeBootstrapNumber` ($m_e(G, r)$), star-activation characterization, and
  comparison bounds between $m_e(G, r)$ and $m(G, r)$ (Eq. `(1)`).

## Formalization Notes

Source: Meysam Miralaei, Ali Mohammadian, and Behruz Tayfeh-Rezaie,
*Bootstrap percolation on the Hamming graphs*, `arXiv:2403.05927`
(`main.tex`, DOI `10.1016/j.disc.2025.114713`).

- In the proof of Theorem 1.2 (`Asymptotics.lean`), instead of citing Rödl's covering
  theorem as an external result, we construct the required covering family directly via
  zero-sum $r$-subsets in $\mathbb{Z}/d\mathbb{Z}$, keeping the formalization self-contained
  under standard Lean axioms.
