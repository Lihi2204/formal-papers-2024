# Stable Tables (`arXiv:2411.09716v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 formalization of Kenny Peng, *"Stable Tables"* (`arXiv:2411.09716v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **One-person table edge case in Proposition 4(iii) (`main.tex`, line 282, `arXiv:2411.09716v1`)**:
   - **Source statement**: For preferences $\pi \in \Pi_n$, Proposition 4(iii) states that if $\pi$ is irregular and $n$ is odd, there exists no stable matching (arguing that every person is preferred when $\pi$ is irregular, so every person must be matched, which is impossible for odd $n$).
   - **Note**: The paper includes $n = 1$ in its standing domain ("for all tables of size $n \ge 1$", line 97; Figure 1; Section 5). When $n = 1$ (which is odd), the sole person has no distinct neighbor around the table, so every profile $\pi \in \Pi_1$ is irregular, no person is preferred by a neighbor, and the empty matching $\mu(0) = 0$ is vacuously stable.
   - **Lean counterexample & repair (`Papers/arxiv_2411_09716/StabilityAnalysis.lean`)**: `isIrregular_fin_one`, `isStable_fin_one_emptyMatching`, and `exists_odd_isIrregular_isStable` exhibit the $n = 1$ witness on `PrefProfile 1` and `TableMatching 1`, while `not_exists_isStable_of_isIrregular_of_odd` proves the sharp statement for all odd $n \ge 3$.

2. **Missing $1/n$ normalization factor in Proposition 6 (`main.tex`, lines 397–402, `arXiv:2411.09716v1`)**:
   - **Source statement**: Proposition 6 states that the probability $f^*(n)$ that a given person is unmatched in a table of $n$ people under randomized greedy matching is
     $$f^*(n) = \sum_{k=0}^{n-3} \frac{(-2)^k (n - 2 - k)}{k!},$$
     and deduces $\lim_{n \to \infty} f^*(n) = 1/e^2$ (line 405).
   - **Note**: Flory's formula $\sum_{k=0}^{m-1} \frac{(-2)^k (m - k)}{k!}$ (with $m = n - 2$) gives the expected *total number* of unmatched vertices on the residual path $P_{n-2}$ after the first random edge is chosen on $C_n$; dividing by $n$ gives the probability that a *given* person is unmatched. Without the factor $\frac{1}{n}$, at $n = 6$ the unnormalized sum evaluates to $\frac{2}{3}$, whereas Section 7's own six-person calculation (line 393) shows that $0$ people are unmatched with probability $\frac{2}{3}$ and $2$ of $6$ people are unmatched with probability $\frac{1}{3}$, so $f^*(6) = \frac{1}{3} \cdot \frac{2}{6} = \frac{1}{9}$. Moreover, as $n \to \infty$, the unnormalized sum grows asymptotically as $n / e^2$ rather than converging to $1 / e^2$.
   - **Lean counterexample & repair (`Papers/arxiv_2411_09716/RandomGreedy.lean`)**: `unnormalizedRandomFormula_six`, `cycleGreedyUnmatchedProb_six`, and `unnormalizedRandomFormula_six_ne_cycleGreedyUnmatchedProb_six` verify the discrepancy at $n = 6$, while `cycleGreedyUnmatchedProb_eq_flory` and `tendsto_cycleGreedyUnmatchedProb` establish the normalized formula $f^*(n) = \frac{1}{n} \sum_{k=0}^{n-3} \frac{(-2)^k (n - 2 - k)}{k!}$ for $n \ge 3$ and its limit $1 / e^2$.

## Source & Attribution

- **Title**: *Stable Tables*
- **Author(s)**: Kenny Peng
- **Copyright**: Copyright © 2024 Kenny Peng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.09716 (`arXiv:2411.09716v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, lemmas, theorems, examples, and asymptotic comparisons in `main.tex` (`arXiv:2411.09716v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Circular-table stable matching model**: involutive neighbor-or-self matchings (`TableMatching n`, proven canonically equivalent to matching subgraphs of `SimpleGraph.cycleGraph n`), strict directional neighbor preferences (`PrefDir`, `PrefProfile n`, `StrictlyPrefers`), natural pairs (`IsNaturalPair`), regular vs. irregular preference profiles (`IsRegular`, `IsIrregular`), preferred seats (`IsPreferred`), blocking pairs (`IsBlockingPair`), and stable matchings (`IsStable`).
- **Structural equilibrium analysis**: the three-condition characterization of stability, existence and uniqueness of the stable matching $\mu_\pi$ for regular profiles, characterization of irregular profiles on even and odd tables (including the $n = 1$ edge case; see `## Formalization Notes`), characterization of unmatched seats via the parity of left/right distances $s_\pi(i)$ and $t_\pi(i)$, characterization of perfect stable matchings via even spacing between natural pairs, and the expected number of stable matchings.
- **Exact unmatched-person probability (Theorem 1)**: closed-form evaluation of $f(n)$ for all odd and even table sizes $n \ge 1$, the double geometric series identity from Appendix A, strict parity bounds relative to $1/9$, small-$n$ values, and convergence $\lim_{n \to \infty} f(n) = 1/9$.
- **Exact all-matched probability (Theorem 2) & bipartite seating**: parity-block enumeration of even-spaced regular strings ($2 \cdot 3^{n/2} - 2$), closed-form evaluation $g(n) = (3^{n/2} - 1) / 2^{n-1}$ for even $n \ge 2$ (and $0$ for odd $n$), exponential convergence $\lim_{n \to \infty} g(n) = 0$, and Gale–Shapley alternating circular seating existence for even tables (both for bipartite preferences and from full preference lists over all $2m - 1$ other people).
- **Comparison with randomized greedy matching (Proposition 6)**: explicit sequential uniform random edge-selection process on finite simple graphs (`greedyMatchingPMF`) bridged to `PMF (TableMatching n)` (`cycleGreedyTableMatchingPMF`), derived Markov path-splitting recurrences and $C_n \to P_{n-2}$ reduction, Flory's formula (including the missing $1/n$ normalization factor in Proposition 6; see `## Formalization Notes`), six-person cycle probabilities, convergence $\lim_{n \to \infty} f^*(n) = 1/e^2$, and the strict comparison $1/9 < 1/e^2$.

## Module Mapping

| Source Section / Statements | Lean Module | Key Declarations (`Papers.arxiv_2411_09716.*`) |
|:--- |:--- |:--- |
| Section 3 (Model) | `Papers/arxiv_2411_09716/Model.lean` | `TableMatching`, `TableMatching.equivCycleMatching`, `PrefDir`, `PrefProfile`, `StrictlyPrefers`, `IsNaturalPair`, `IsRegular`, `IsIrregular`, `IsPreferred`, `IsBlockingPair`, `IsStable` |
| Sections 4 & 6 (Analysis & All-Matched Probability) | `Papers/arxiv_2411_09716/SeatDistance.lean` | `leftDistToRight`, `rightDistToLeft`, `isPreferred_iff_dist_eq_one`, `nextNaturalPairDist`, `naturalPairGap`, `IsEvenSpaced` |
| Section 4 (Lemma 3, Proposition 4, Lemma 5) | `Papers/arxiv_2411_09716/StabilityAnalysis.lean` | `isStable_iff_conditions`, `isStable_iff_isPerfect_of_isIrregular_of_even`, `not_exists_isStable_of_isIrregular_of_odd`, `uniqueStableMatching`, `existsUnique_isStable_of_isRegular`, `isUnmatched_uniqueStableMatching_iff` |
| Section 4 (Analysis of Stable Matchings) | `Papers/arxiv_2411_09716/StabilityEvenSpacing.lean` | `isPerfect_uniqueStableMatching_iff`, `expectedNumStableMatchings`, `expectedNumStableMatchings_two`, `expectedNumStableMatchings_two_mul`, `tendsto_expectedNumStableMatchings` |
| Sections 1, 5 & Appendix A (Theorem 1, Figure 1, Proposition 7) | `Papers/arxiv_2411_09716/UnmatchedProb.lean` | `unmatchedProbGivenPref`, `probUnmatched`, `even_double_sum_eq`, `probUnmatched_even`, `probUnmatched_odd`, `one_ninth_lt_probUnmatched_of_odd`, `probUnmatched_lt_one_ninth_of_even`, `tendsto_probUnmatched` |
| Sections 1, 2 & 6 (Theorem 2, Figure 2, Related Work) | `Papers/arxiv_2411_09716/AllMatchedProb.lean` | `allMatchedGivenPref`, `probAllMatched`, `probAllMatched_odd`, `probAllMatched_even`, `tendsto_probAllMatched`, `exists_bipartite_stable_matching`, `exists_seating_perfect_stable_matching`, `exists_seating_perfect_stable_matching_of_full_prefs` |
| Section 7 (Randomized Greedy Stochastic Process) | `Papers/arxiv_2411_09716/GreedyProcess.lean` | `greedyMatchingPMF`, `isMaximalMatchingOn_of_mem_support`, `greedyMatchingPMF_union`, `greedyMatchingPMF_image`, `greedyExpectedUnmatched`, `greedyAllMatchedProb`, `greedyVertexUnmatchedProb` |
| Section 7 (Random Matching Comparison, Proposition 6) | `Papers/arxiv_2411_09716/RandomGreedy.lean` | `pathGraph`, `pathGreedyUnmatchedExpected`, `cycleGreedyUnmatchedProb`, `cycleGreedyTableMatchingPMF`, `cycleGreedyUnmatchedProb_eq_tableMatching`, `cycleGreedyAllMatchedProb_eq_tableMatching`, `floryPathFormula`, `cycleGreedyUnmatchedProb_eq_flory`, `tendsto_cycleGreedyUnmatchedProb`, `one_ninth_lt_exp_neg_two` |
