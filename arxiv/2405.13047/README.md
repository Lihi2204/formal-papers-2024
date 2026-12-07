# A One-Line Proof of a Minimax Theorem (for a Notion of Curvature on Finite Graphs) (`arXiv:2405.13047v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yi C. Huang's note *A one-line proof of a minimax theorem (for a notion of curvature on finite graphs)* (`arXiv:2405.13047v1`, 2024-05-18).

## Scope

- **Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  All mathematical definitions, identities, inequalities, and observations in
  `Hua-SteinerMinMax.ltx`, with zero `sorry`s and zero additional
  axioms. Specifically, this covers:
  1. Steinerberger's distance-matrix curvature equation $D w = n \cdot \mathbf{1}$ on finite
     simple graphs (`SimpleGraph.distanceMatrix ℝ`, both general and connected) and finite
     pseudo-metric spaces (`Metric.distMatrix`), together with unconditional strict positivity
     $0 < \|w\|_{\ell^1}$ for any solution $w \in \mathbb{R}^V$ on a nonempty finite vertex set $V$.
  2. Huang's one-line inner-product chain
     $$n = (n \cdot \mathbf{1}, \mathcal{P}) = (D w, \mathcal{P}) = (w, D \mathcal{P}) \in [A \|w\|_{\ell^1}, B \|w\|_{\ell^1}]$$
     in both `dotProduct` (`⬝ᵥ`) and Euclidean inner-product (`EuclideanSpace ℝ V`) forms.
  3. Steinerberger's two-sided minimax inequality under $\min_i w_i \ge 0$,
     $$A := \min_{u \in V} \sum_{v \in V} d(u, v) \mathcal{P}(v) \le \frac{n}{\|w\|_{\ell^1}} \le \max_{u \in V} \sum_{v \in V} d(u, v) \mathcal{P}(v) =: B,$$
     formulated across probability mass functions (`PMF V`), Borel/discrete probability measures
     (`MeasureTheory.Measure V` with `[IsProbabilityMeasure P]`, in both singleton-mass sum and
     Bochner integral forms), standard simplex weights (`StdSimplex ℝ V`), and explicit
     probability vectors, together with saddle-point attainment at $\mathcal{P}^* = w / \|w\|_{\ell^1}$
     yielding the exact minimax value identity
     $$\sup_{\mathcal{P}} \min_{u \in V} \sum_{v \in V} d(u, v) \mathcal{P}(v) = \frac{n}{\|w\|_{\ell^1}} = \inf_{\mathcal{P}} \max_{u \in V} \sum_{v \in V} d(u, v) \mathcal{P}(v).$$
  4. Huang's observation that the upper bound $\frac{n}{\|w\|_{\ell^1}} \le B$ (and
     $(w, D \mathcal{P}) \le B \|w\|_{\ell^1}$) holds unconditionally for arbitrary signed
     solutions to $D w = n \cdot \mathbf{1}$, without assuming $\min_i w_i \ge 0$.
  5. Concrete connected-graph benchmarks and sharpness witnesses on the $5$-vertex house graph
     ($\min_i w_i = 5/14 > 0$, non-regular, three-valued curvature), the $3$-vertex path $P_3$
     (boundary case $\min_i w_i = 0$), and the $4$-vertex star $K_{1,3}$ (signed curvature with
     $\min_i w_i = -4/3 < 0$, satisfying the universal upper bound $3/4 \le B$ while demonstrating
     failure of the lower bound $A \le 3/4$).

## Formalization Notes

No mathematical divergences relative to `arXiv:2405.13047v1` were required. All paper-specific
definitions and theorems are scoped inside `namespace Papers.arxiv_2405_13047` (with `Matrix`,
`SimpleGraph`, `Metric`, and `PMF` sub-namespaces) so that they do not pollute external namespaces,
while covering both the finite-graph statements in the source note and general symmetric
nonnegative matrix, finite pseudometric space, `PMF`, and `Measure` formulations.

## Source & Attribution

- **Title**: *A one-line proof of a minimax theorem (for a notion of curvature on finite graphs)*
- **Author**: Yi C. Huang (Yunnan Normal University; Tsinghua University; Nanjing Normal University)
- **Source preprint**: [https://arxiv.org/abs/2405.13047v1](https://arxiv.org/abs/2405.13047v1)
  (`arXiv:2405.13047v1`, submitted 2024-05-18)
- **Copyright**: Copyright © 2024 Yi C. Huang (retained under the source license)
- **Source paper license**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legalcode:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of warranties**: Under Section 5 of the CC BY 4.0 license, the source material is
  provided as-is and without warranties of any kind.
- **Modifications / adaptation notice**: The Lean 4 modules in `Papers/arxiv_2405_13047.lean` and
  `Papers/arxiv_2405_13047/`, together with `README.md`, are an AI-generated
  formalization adapted from the source preprint.
- **Non-endorsement notice**: The original author has not reviewed or endorsed this adaptation, and
  no endorsement by or affiliation with the original author is implied.

## Module Overview

- [`Papers/arxiv_2405_13047.lean`](Papers/arxiv_2405_13047/): Umbrella module re-exporting all
  three submodules.
- [`OneLineChain.lean`](Papers/arxiv_2405_13047/OneLineChain.lean): Symmetric nonnegative matrix and distance-matrix
  curvature linear algebra, unconditional $\ell^1$-norm positivity for solutions of
  $D w = n \cdot \mathbf{1}$, Huang's one-line inner-product chain (`⬝ᵥ` and `EuclideanSpace`),
  two-sided minimax bounds, signed-curvature upper bounds, and `StdSimplex` equilibrium
  saddle-point attainment across `Matrix`, `SimpleGraph` (general and `Connected`), and `Metric`.
- [`GraphExamples.lean`](Papers/arxiv_2405_13047/GraphExamples.lean): Connected finite graph constructions, exact
  shortest-path distance matrices, and exact curvature solutions for the $5$-vertex house graph
  (`SimpleGraph.houseFinFive`), the $3$-vertex path $P_3$ (`SimpleGraph.pathFinThree`), and the
  $4$-vertex star $K_{1,3}$ (`SimpleGraph.starFinFour`).
- [`Minimax.lean`](Papers/arxiv_2405_13047/Minimax.lean): Connected-graph metric properties, discrete probability (`PMF V`)
  and measure-theoretic (`MeasureTheory.Measure V` with `[IsProbabilityMeasure P]`) formulations of
  Steinerberger's minimax inequality, Huang's one-line chain, Huang's signed-curvature upper bound,
  the exact saddle-point minimax identity on `PMF V`, and direct instantiations on `houseFinFive`,
  `pathFinThree`, and `starFinFour`.

## Source Correspondence

| Source (`arXiv:2405.13047v1`, `Hua-SteinerMinMax.ltx`) | Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Distance matrix $D = (d(v_i, v_j))_{i,j=1}^n$ and curvature equation $D w = n \cdot \mathbf{1}$ (lines 332–336) | `OneLineChain.lean`, `Minimax.lean` | `SimpleGraph.distanceMatrix`, `Metric.distMatrix`, `Matrix.norm_toLp_one_pos_of_mulVec_eq_card_smul_one`, `SimpleGraph.two_le_card_of_distanceMatrix_mulVec_eq_card_smul_one`, `SimpleGraph.Connected.distanceMatrix_triangle` |
| Steinerberger's minimax theorem $A \le \frac{n}{\|w\|_{\ell^1}} \le B$ under $\min_i w_i \ge 0$ (lines 337–338) | `OneLineChain.lean`, `Minimax.lean` | `SimpleGraph.ciInf_sum_dist_pmf_le_card_div_norm_le_ciSup`, `SimpleGraph.Connected.inf'_sum_dist_pmf_le_card_div_norm_le_sup'`, `SimpleGraph.ciInf_integral_dist_le_card_div_norm_le_ciSup`, `SimpleGraph.ciSup_ciInf_eq_ciInf_ciSup_sum_dist_pmf`, `Metric.ciInf_sum_dist_pmf_le_card_div_norm_le_ciSup` |
| One-line inner-product chain $n = (n \cdot \mathbf{1}, \mathcal{P}) = (D w, \mathcal{P}) = (w, D \mathcal{P}) \in [A \|w\|_{\ell^1}, B \|w\|_{\ell^1}]$ (lines 340–341) | `OneLineChain.lean`, `Minimax.lean` | `Matrix.one_line_minimax_chain`, `Matrix.one_line_minimax_chain_inner`, `SimpleGraph.one_line_minimax_chain_pmf`, `SimpleGraph.Connected.one_line_minimax_chain_pmf`, `SimpleGraph.Connected.one_line_minimax_chain_integral` |
| Upper bound $\frac{n}{\|w\|_{\ell^1}} \le B$ beyond $\min_i w_i \ge 0$ (line 342) | `OneLineChain.lean`, `GraphExamples.lean`, `Minimax.lean` | `Matrix.card_div_norm_toLp_one_le_sup'_mulVec`, `SimpleGraph.card_div_norm_le_ciSup_sum_dist_pmf`, `SimpleGraph.Connected.card_div_norm_le_sup'_sum_dist_pmf`, `SimpleGraph.card_div_norm_le_ciSup_integral_dist`, `SimpleGraph.starFinFour_signed_upper_bound_and_sharpness` |
