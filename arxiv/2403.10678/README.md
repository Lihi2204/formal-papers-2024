# Formalization of *On the $N$-set occupancy problem* (`arXiv:2403.10678`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the $N$-set occupancy problem* by Ciprian Demeter and Ruixiang Zhang (`arXiv:2403.10678`). All definitions, theorems, propositions, lemmas, corollaries, and examples in the compiled preprint (`main.tex`) are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. Open questions posed in the paper (`Question14` and `Question9`) are formulated as `Prop` definitions.

## Source & Attribution

- **Title**: *On the $N$-set occupancy problem*
- **Author(s)**: Ciprian Demeter, Ruixiang Zhang
- **Copyright**: Copyright © 2024 Ciprian Demeter, Ruixiang Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.10678v2 (`arXiv:2403.10678v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

Every result is proved inside `namespace Papers.arxiv_2403_10678` under standard Lean axioms. Implicit asymptotic constants (`O(·)`, `\lesssim`, `\gtrsim`, `\sim`) in the source preprint are represented explicitly with existential positive constants and thresholds `N₀`, matching the mathematical generality of the source statements.

Reusable mathematical prerequisites and upstream components used directly in the formalization:

- `PaperLib.Combinatorics.SetFamily.SubsetCovering`: general `(k, l)`-subset coverings (`Finset.IsSubsetCovering`), Turán covering numbers (`Finset.turanCoveringNumberOn`, `Finset.turanCoveringNumber`), the double-counting lower bound `choose_div_le_turanCoveringNumber`, and the Erdős–Spencer double-counting upper bound `turanCoveringNumber_le_erdos_spencer` (Section 2, Theorem 2.3).
- `TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable` (`TauCeti.BadlyApproximable`) and `PaperLib.Algebra.ContinuedFractions.QuadraticPeriodic` (`Real.IsQuadraticIrrational.badlyApproximable`): badly approximable numbers and quadratic irrationals used in the fractional-part examples of Section 4.
- `PaperLib.Combinatorics.Ramsey.DiagonalBounds` (`SimpleGraph.cliqueRamsey`, `SimpleGraph.lt_cliqueRamsey_iff`, `SimpleGraph.two_pow_div_two_lt_cliqueRamsey`): Erdős's lower-bound diagonal Ramsey coloring bound used for the Section 4 line 410 remark.
- Mathlib's `EuclideanSpace ℝ (Fin 2)`, `segment ℝ`, `Finset.powersetCard`, `MeasureTheory.essSup`, `Metric.externalCoveringNumber`, `Metric.thickening`, and `Real.exists_rat_abs_sub_le_and_den_le` (Dirichlet's theorem).

## Module Structure & Main Declarations

- `Papers/arxiv-2403.10678.lean` — root import module re-exporting all components below.
- `Papers/arxiv-2403.10678/Defs.lean` — Section 1 definitions and baseline properties:
  - `occupancyConstant`: abstract $N$-set occupancy constant $C(\mathcal{S})$ on `Fin (N ^ 2)` (Definition 1.1), together with `occupancyConstant_all`, `occupancyConstant_eq_zero_of_card_lt`, and `exists_large_disjoint_family`.
  - `gridEquiv`, `gridSquare`, `openGridSquare`, `gridSquareIdx`, `gridSquareCenter`: $1/N \times 1/N$ grid partition of $[0, 1]^2$.
  - `tubeOfSegment`, `tubeFamily`, `tubeOccupancyConstant`, `card_tubeOfSegment_le`, `Question14`: segment tubes $\mathcal{T}_N$, the $4N$ square-count bound, and Question 1.2.
- `Papers/arxiv-2403.10678/ArbitraryUpperBounds.lean` — Section 2 upper bounds:
  - `occupancyConstant_le_log_div_log_log`: Proposition 2.1, proving $C(\mathcal{S}) \le \beta \log N / \log\log N$ when $|\mathcal{S}| \le N^{1+s}$ and $\beta > 1 + s$.
  - `exists_sparse_subset_occupancy_le_const`: sparse $N^{1-\varepsilon}$-subset remark following Proposition 2.1.
  - `occupancyConstant_le_sixteen_mul`, `occupancyConstant_le_of_card_le_mul`, `occupancyConstant_le_of_card_le_const_mul`: Proposition 2.6, establishing $C(\mathcal{S}) \le 16 K$ whenever $|\mathcal{S}| \le K N$.
- `Papers/arxiv-2403.10678/CoveringLowerBounds.lean` — Section 2 lower bounds and Section 3 self-similar construction:
  - `exists_family_occupancyConstant_ge`: Theorem 2.4 via `Finset.turanCoveringNumber_le_erdos_spencer`, giving uniform families with $C(\mathcal{S}) \ge m$ and matching element-degree bounds.
  - `sum_degree_eq`, `sum_degree_le_of_card_le`, `avg_degree_le_of_card_le`: double-counting average-degree remarks.
  - `exists_sparse_family_occupancyConstant_ge_log`: Corollary 2.5 matching Proposition 2.1 up to constants.
  - `exists_deterministic_family_occupancyConstant_ge_of_dvd`, `exists_deterministic_family_occupancyConstant_ge`, `exists_deterministic_sparse_family_occupancyConstant_ge_log`: deterministic sub-block construction.
  - `tubeOccupancyConstant_sq_le`, `tubeOccupancyConstant_pow_two_pow_le`, `tubeOccupancyConstant_pow_two_pow_le_rpow`, `tubeOccupancyConstant_sq_le_four_mul`: Section 3 self-similar bound $C(\mathcal{T}_{M^2}) \le C(\mathcal{T}_M)^2$ and $N^\varepsilon$ propagation at scales $2^{2^n}$.
- `Papers/arxiv-2403.10678/TubeUpperBounds.lean` — tube covering, Section 2 upper bound on $C(\mathcal{T}_N)$, and Section 3 examples:
  - `tubeFamily_exists_sq_cover`, `tubeOccupancyConstant_le_log_div_log_log`: explicit $O(N^2)$-size covering of $\mathcal{T}_N$ by $O(N)$-element rounded tubes, proving $C(\mathcal{T}_N) \le C \log N / \log\log N$.
  - `tubeOccupancyConstant_pow_two_pow_le_rpow_eventually`: unconditional Section 3 bound $C(\mathcal{T}_{2^{2^n}}) \le (2^{2^n})^\varepsilon$ for sufficiently large $n$.
  - `pack_corner_square_tube_inter_le`: second explicit $O(\sqrt{N})$ example from Section 3, packing all $M^2$ fine squares inside a single $1/M$-square.
  - `parabola_curve_tube_inter_le`, `tubeOccupancyConstant_le_nine_mul_sqrt`: third explicit $O(\sqrt{N})$ example from Section 3 along the strictly convex parabola $y = x^2$, holding for all $N \ge 1$.
- `Papers/arxiv-2403.10678/PermutationAttempt.lean` — Section 4 setup and Lipschitz obstruction:
  - `permPoint`, `lineTube`, `cSlope`, `slopeInterval`, `maxIntervalOverlap`, `lineTube_card_equiv_maxIntervalOverlap`, `Question9`: Lemma 4.1 equivalence up to constants between $\sup_{\alpha, \beta} |T_{\alpha,\beta} \cap \mathcal{P}|$ and $\max_n \Vert \sum_{m \neq n} 1_{I_{n,m}} \Vert_{L^\infty}$, plus Question 4.2.
  - `dyadicSlopeSet`, `sum_inv_dist_dyadicSlopeSet_le_of_maxIntervalOverlap`: dyadic slope decomposition $A_j(n)$ and harmonic bounds `(1)` and `(2)`.
  - `double_sum_inv_dist_eq`, `harmonic_double_sum_ge`, `lipschitz_exists_dyadic_sum_ge_log`, `lipschitz_exists_lineTube_ge_log`: Proposition 4.3 giving a $\gtrsim \log N$ tube intersection for Lipschitz configurations.
- `Papers/arxiv-2403.10678/SubsetHarmonicSums.lean` — Section 4 subset harmonic sums and red/blue coloring bounds:
  - `subset_harmonic_double_sum_sim`: Section 4, Equation (4) proving $\sum_{n \neq m \in S} \frac{1}{|n-m|} \sim N \log N$ for dense subsets $S \subseteq \{1, \dots, N\}$ with $|S| \ge c N$.
  - `mem_sdiff_dyadicSlopeSet_zero_iff`, `mem_sdiff_dyadicSlopeSet_zero_iff_exists`, `harmonic_blue_red_sum_le`: red/blue $K_N$ edge-coloring characterization and total harmonic bounds $\le B_1 N$ on blue edges and $\le 2 B_2 N$ on red edges under `(1)` and `(2)`.
  - `exists_twoColoring_no_monochromatic_clique_log`: Erdős's lower-bound Ramsey two-coloring of $K_N$ avoiding monochromatic cliques of order $k \sim \log N$ (Section 4, line 410).
- `Papers/arxiv-2403.10678/PermutationExamples.lean` — Section 4 Theorem 4.4 and counterexamples:
  - `quasiPerm_of_inv_dist_gap`: Theorem 4.4 showing $|f(n) - f(m)| \ge c / |n - m|$ yields a quasi-permutation satisfying `(1)` and `(2)`.
  - `fract_mul_badlyApproximable_gap`, `fract_mul_quadraticIrrational_gap`: fractional-part realizations for badly approximable numbers and quadratic irrationals.
  - `irrational_fract_lineTube_ge_sqrt`, `irrational_fract_maxIntervalOverlap_ge_sqrt`: Dirichlet collinearity failure giving $\lfloor \sqrt{N} \rfloor$ points in a line tube and $\gtrsim \sqrt{N}$ interval overlap for every irrational $\theta$.
  - `bitReversePerm`, `bitReversePerm_involutive`, `bitReversePerm_eq_sum`, `card_fixedPoints_bitReversePerm_ge`, `bitReversePerm_lineTube_ge_sqrt`, `bitReversePerm_maxIntervalOverlap_ge_sqrt`: base-2 bit-reversal permutation and its $2^{\lfloor t/2 \rfloor}$ palindrome fixed points on the diagonal.
- `Papers/arxiv-2403.10678/ADRegularLowerBound.lean` — Section 5 AD-regularity lower bound:
  - `HasRadiusCoveringBound`, `IsADRegular`, `hasRadiusCoveringBound_of_adRegular`, `exists_isADRegular_and_hasRadiusCoveringBound`: scale-by-scale ball-covering condition, sufficiency of AD-regularity, and explicit $N$-set witness construction.
  - `adRegular_exists_tube_inter_ge_log`, `isADRegular_exists_tube_inter_ge_log`: Proposition 5.1 and its AD-regular corollary, producing a tube meeting $S'$ in at least $c \log N$ squares.

## Formalization Notes

See [Formalization Notes](#formalization-notes) (`None.`).

Formalized source: Ciprian Demeter and Ruixiang Zhang, *On the $N$-set occupancy problem* (`arXiv:2403.10678`, `main.tex`).
