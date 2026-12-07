# Hardness and Approximability of Dimension Reduction on the Probability Simplex

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Roberto Bruno, *"Hardness and Approximability of Dimension Reduction on the Probability Simplex"* (`arXiv:2407.16352v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled source `ArXiv.tex` of Roberto Bruno, *"Hardness and Approximability of Dimension Reduction on the Probability Simplex"*, `arXiv:2407.16352v1` (*Algorithms* 2024, 17(7), 296).

### 1. Membership of the Output of Unmodified `GreedyApprox` in $\mathcal{A}_m(p)$ (Section 4, Lemma 2 and Theorem 2)

- **Compiled source location (`arXiv:2407.16352v1`)**:
  - Section 2 (`ArXiv.tex`, Eq. (1), lines 222–225 and lines 250–251) defines the $(n - 1)$-dimensional ordered positive simplex
    $$\mathcal{P}_n = \left\{ p = (p_1, \dots, p_n) \;\middle|\; p_1 \ge \dots \ge p_n > 0,\; \sum_{i=1}^n p_i = 1 \right\}$$
    and defines $\mathcal{A}_m(p)$ as the set of all $q \in \mathcal{P}_m$ that are aggregations of $p$.
  - Section 4, Algorithm 1 (`GreedyApprox`, `ArXiv.tex`, lines 507–527) initializes $lb_j^0 = 0$ for every bin $j \in \{1, \dots, m\}$, places each item $p_{i+1}$ ($i = 0, \dots, n - 1$) into the smallest bin index $j$ satisfying $lb_j^i + p_{i+1} < \bigl(1 + \sum_{r=1}^m p_r\bigr) lb(p)_j$, and returns $\overline{q} = (lb_1^n, \dots, lb_m^n)$ without post-sorting.
  - Lemma 2 (`\label{th:soundness}`, `ArXiv.tex`, lines 534–541) and Theorem 2 (`\label{th:approximation}`, `ArXiv.tex`, lines 624–633) state that for every $p \in \mathcal{P}_n$ and $m < n$, `GreedyApprox` produces $\overline{q} \in \mathcal{A}_m(p) \subseteq \mathcal{P}_m$.

- **Note**:
  While `GreedyApprox` always assigns every component of $p$ to a valid bin and satisfies both the strict overstuffing bound $\overline{q}_j < \bigl(1 + \sum_{r=1}^m p_r\bigr) lb(p)_j$ and the divergence guarantee $D(\overline{q} \Vert p) < OPT + 1$, its unmodified output $\overline{q}$ need not satisfy the two structural conditions $q_m > 0$ and $q_1 \ge \dots \ge q_m$ required for membership in $\mathcal{P}_m$ (and hence $\mathcal{A}_m(p)$):
  1. **Zero-load trailing bin ($q_m = 0$)**: For $n = 3$, $m = 2$, and $p = (9/10, 1/20, 1/20) \in \mathcal{P}_3$, we have $\sum_{r=1}^2 p_r = 19/20$, $lb(p) = (18/19, 1/19)$, and bin $1$ threshold $(1 + 19/20) \cdot (18/19) = 351/190 > 1$. All three items are placed into bin $1$, yielding $\overline{q} = (1, 0) \notin \mathcal{P}_2$ because $\overline{q}_2 = 0$.
  2. **Strictly positive but unsorted bin loads ($q_2 < q_3$)**: For $n = 8$, $m = 4$, and $p = (0.14, 0.14, 0.14, 0.14, 0.11, 0.11, 0.11, 0.11) \in \mathcal{P}_8$, we have $\sum_{r=1}^4 p_r = 0.56$, $lb(p) = (1/4, 1/4, 1/4, 1/4)$, and uniform bin threshold $(1 + 0.56)/4 = 0.39$. First-Fit packs two $0.14$ items into bin $1$ ($0.28$), two $0.14$ items into bin $2$ ($0.28$), three $0.11$ items into bin $3$ ($0.33$, since $0.28 + 0.11 = 0.39$ is not strictly below $0.39$), and the final $0.11$ item into bin $4$ ($0.11$), producing $\overline{q} = (0.28, 0.28, 0.33, 0.11) \notin \mathcal{P}_4$ since $\overline{q}_2 = 0.28 < 0.33 = \overline{q}_3$ even though every coordinate of $\overline{q}$ is strictly positive.

- **Lean counterexamples (`Papers/arxiv_2407_16352/Errata.lean`)**:
  - `counterexample1Dist`, `counterexample1Dist_mem`, `greedyApprox_counterexample1`, `counterexample1_not_mem_aggregationSet`, `not_forall_greedyApprox_mem_aggregationSet`.
  - `counterexample2Dist`, `counterexample2Dist_mem`, `greedyApprox_counterexample2`, `counterexample2_greedyApprox_pos`, `counterexample2_not_mem_aggregationSet`, `not_forall_greedyApprox_mem_aggregationSet_of_pos`.

- **Formalized statements and repair (`Papers/arxiv_2407_16352/Approximation.lean`)**:
  - **Exact unmodified algorithm (`weakAggregationSet`)**: `lemma2_weak_soundness` and `theorem2_weak_approximation` prove that unmodified `greedyApprox` always produces a valid probability distribution aggregated from $p$ (`greedyApprox p m hm.le ∈ weakAggregationSet p m`) satisfying $D(\overline{q} \Vert lb(p)) < \log_2\bigl(1 + \sum_{i=1}^m p_i\bigr)$ and $D(\overline{q} \Vert p) < OPT + 1$ (treating $0 \log_2(0 / p_i) = 0$).
  - **Sharp repaired algorithm into $\mathcal{A}_m(p)$ (`seededSortedGreedyApprox`)**: Pre-seeding each bin $j \in \{1, \dots, m\}$ with item $p_j > 0$ (`seededGreedyApprox`), packing the remaining items $p_{m+1}, \dots, p_n$ by First-Fit under the same capacity threshold $(1 + \sum_{r=1}^m p_r) lb(p)_j = lb(p)_j + p_j$, and sorting the final $m$ bin weights in non-increasing order (`seededSortedGreedyApprox`) guarantees strict positivity and non-increasing order (`seededSortedGreedyApprox_mem_aggregationSet`). By the Hardy–Littlewood–Pólya rearrangement inequality (`klDivBase2_comp_perm_le_of_antitone`), sorting the bin weights non-increasingly against the non-increasing vector $lb(p)$ never increases $D(\cdot \Vert lb(p))$, yielding $\hat{q} \in \mathcal{A}_m(p)$ with $D(\hat{q} \Vert p) < OPT + 1$ (`theorem2_sharp_approximation`).

## Source & Attribution

- **Title**: *Hardness and Approximability of Dimension Reduction on the Probability Simplex*
- **Author(s)**: Roberto Bruno
- **Copyright**: `\copyrightyear{2023}` (Copyright © 2024 the author(s), retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2407.16352 (`arXiv:2407.16352v1`); DOI: https://doi.org/10.3390/a17070296; *Algorithms* 2024, 17(7), 296
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every definition, problem statement, lemma, theorem, algorithm, and tightness example in `arXiv:2407.16352v1` (Sections 2–5) is formalized inside `namespace Papers.arxiv_2407_16352` on canonical shared probability, information-theory, and computational-complexity carriers (`ProbabilityTheory.IsProbDist`, `InformationTheory.discreteKLDiv`, `InformationTheory.pmfEntropyBase`, `Computability.ThreePartitionInstance`, `Computability.ComputableInPolyTime`, `Computability.IsNPHard`) under standard Lean axioms:

1. **Ordered positive simplex, aggregations, and prefix lower bound (Section 2)**:
   - Ordered strictly positive probability simplex $\mathcal{P}_n$ (`IsSortedPosSimplex`, `sortedPosSimplexSet`), partition-based and deterministic-map aggregations (`IsFinsetPartition`, `IsAggregationOf`, `isAggregationOf_iff_exists_fun`), unordered/nonnegative aggregations (`weakAggregationSet`), and ordered strictly positive aggregations $\mathcal{A}_m(p)$ (`aggregationSet`), with nonemptiness (`exists_mem_aggregationSet`), finiteness (`finite_aggregationSet`), and attainment of the minimum (`optDiv`, `optDiv_attained`).
   - Base-$2$ Kullback–Leibler divergence $D(q \Vert p)$ (`klDivBase2`), base-$2$ Shannon entropy $H(q)$ (`InformationTheory.shannonEntropyBase2`, `shannonEntropyBase2_eq_logb_iff`), normalized prefix distribution $lb(p) \in \mathcal{P}_m$ (`lowerBoundDist`), and **Lemma 1** (`lemma1_lowerBound`: $D(q \Vert p) \ge D(lb(p) \Vert p) = -\log_2 \sum_{i=1}^m p_i$).
2. **Polynomial-time unary reduction from 3-Partition and strong $\mathrm{NP}$-hardness (Section 3)**:
   - Rational unary decision problem for KL-divergence simplex aggregation (`SimplexAggInstance`, `simplexAggLanguage`, `encodeUnarySimplexAgg`) with non-vacuity witnesses (`exists_mem_and_not_mem_simplexAggLanguage`) and encoding injectivity (`encodeUnarySimplexAgg_injective`).
   - Polynomial-time descending counting sort (`descCountSort`), the Eq. (3) probability distribution construction (`threePartitionToSimplexDist`, `threePartitionToSimplexAgg`), **Theorem 1** (`theorem1_dist_iff`, `theorem1_iff`), multi-stack Turing machine polynomial-time computability (`computableInPolyTime_threePartitionToSimplexAgg`), and strong $\mathrm{NP}$-hardness (`simplexAggLanguage_isNPHard`, `simplexAggLanguage_isStronglyNPHard`), backed by the strong $\mathrm{NP}$-hardness of unary 3-Partition (`Computability.isStronglyNPHard_threePartition` in `PaperLib.Computability.Complexity.ThreePartition.PolyTime`).
3. **First-Fit overstuffing approximation algorithm and statement repairs (Section 4)**:
   - Exact formalization of unmodified Algorithm 1 (`GreedyApprox` as `greedyApprox`), proving **Lemma 2** (`lemma2_weak_soundness`), **Lemma 3** (`lemma3_rel_entropy_sum`), and **Theorem 2** (`theorem2_weak_approximation`: $\overline{q} \in \mathrm{weakAggregationSet}(p, m)$ and $D(\overline{q} \Vert p) < OPT + 1$).
   - Explicit counterexamples in `Errata.lean` (`counterexample1Dist`, `counterexample2Dist`) showing that unmodified `GreedyApprox` can output a zero-load trailing bin or an unsorted positive load vector, together with a pre-seeded sorted variant (`seededSortedGreedyApprox`) proved via the Hardy–Littlewood–Pólya rearrangement inequality (`klDivBase2_comp_perm_le_of_antitone`) to land inside $\mathcal{A}_m(p)$ while preserving $D(\hat{q} \Vert p) < OPT + 1$ (`theorem2_sharp_approximation`). See `## Formalization Notes` for details.
4. **Asymptotic tightness of the $+1$ additive bound (Section 5)**:
   - Formalization of $p(\varepsilon) = (1/2 - \varepsilon, 1/2 - \varepsilon, 2\varepsilon) \in \mathcal{P}_3$ (`tightnessDist`), showing `greedyApprox` outputs $(1 - 2\varepsilon, 2\varepsilon) \in \mathcal{A}_2(p(\varepsilon))$ (`tightness_greedyApprox_eq`) with $\lim_{\varepsilon \to 0^+} D(\overline{q}(\varepsilon) \Vert p(\varepsilon)) = 1$ (`tightness_greedyApprox_limit`), while $q^*(\varepsilon) = (1/2 + \varepsilon, 1/2 - \varepsilon) \in \mathcal{A}_2(p(\varepsilon))$ is the optimal aggregation with $OPT(p(\varepsilon)) = (1/2 + \varepsilon)\log_2\frac{1/2 + \varepsilon}{1/2 - \varepsilon}$ (`tightness_optDiv_eq`) and $\lim_{\varepsilon \to 0^+} OPT(p(\varepsilon)) = 0$ (`tightness_optDiv_limit`).

Note: the asymptotic $O(n \log m)$ balanced binary search tree implementation remark following Algorithm 1 (`ArXiv.tex`, lines 529–533) is informal algorithmic commentary rather than a numbered theorem; polynomial-time complexity of the hardness reduction is formalized in full on multi-stack Turing machines (`Turing.FinTM2`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2407.16352v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Top-level export | `Papers/arxiv_2407_16352.lean` | Re-exports `Defs`, `HardnessDefs`, `Hardness`, `HardnessPoly`, `Approximation`, `Errata` |
| Section 2 (Problem 1, Lemma 1) | `Papers/arxiv_2407_16352/Defs.lean` | `IsSortedPosSimplex`, `sortedPosSimplexSet`, `IsAggregationOf`, `weakAggregationSet`, `aggregationSet`, `klDivBase2`, `shannonEntropyBase2_eq_logb_iff`, `lowerBoundDist`, `lemma1_lowerBound`, `optDiv`, `optDiv_attained` |
| Section 3 (Decision problem & sorting) | `Papers/arxiv_2407_16352/HardnessDefs.lean` | `SimplexAggInstance`, `SimplexAggInstance.IsWellFormed`, `SimplexAggInstance.dist`, `SimplexAggInstance.HasAggWithin`, `simplexAggLanguage`, `yesWitnessSimplexAgg`, `noWitnessSimplexAgg`, `exists_mem_and_not_mem_simplexAggLanguage`, `encodeUnarySimplexAgg`, `encodeUnarySimplexAgg_injective`, `descCountSort` |
| Section 3 (Eq. (3) & Theorem 1) | `Papers/arxiv_2407_16352/Hardness.lean` | `threePartitionToSimplexDist`, `threePartitionToSimplexDist_mem_sortedPosSimplexSet`, `theorem1_dist_iff`, `threePartitionToSimplexAgg`, `threePartitionToSimplexAgg_isWellFormed`, `theorem1_iff` |
| Section 3 (Poly-time reduction & hardness) | `Papers/arxiv_2407_16352/HardnessPoly.lean` | `computableInPolyTime_threePartitionToSimplexAgg`, `polyTimeManyOneReducible_threePartition_simplexAgg`, `simplexAggLanguage_isNPHard`, `simplexAggLanguage_isStronglyNPHard` |
| Section 4 (Algorithm 1, Lemmas 2–3, Theorem 2) & Section 5 (Tightness) | `Papers/arxiv_2407_16352/Approximation.lean` | `greedyApprox`, `lemma2_weak_soundness`, `lemma3_rel_entropy_sum`, `theorem2_weak_approximation`, `seededSortedGreedyApprox`, `klDivBase2_comp_perm_le_of_antitone`, `theorem2_sharp_approximation`, `tightnessDist`, `tightness_greedyApprox_eq`, `tightness_greedyApprox_limit`, `tightness_optDiv_eq`, `tightness_optDiv_limit` |
| Section 4 statement discrepancy counterexamples | `Papers/arxiv_2407_16352/Errata.lean` | `counterexample1Dist`, `counterexample1_not_mem_aggregationSet`, `counterexample2Dist`, `counterexample2_greedyApprox_pos`, `counterexample2_not_mem_aggregationSet`, `not_forall_greedyApprox_mem_aggregationSet`, `not_forall_greedyApprox_mem_aggregationSet_of_pos` |
