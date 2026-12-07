# Formalization of `arXiv:2410.16968v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies verified against the compiled LaTeX source
(`arxiv.tex`, `arXiv:2410.16968v2`, Shay Golan and Arseny M.
Shur, *Expected Density of Random Minimizers*), together with the Lean 4 disproofs, repaired
statements, and non-vacuity checks formalized in `Papers/arxiv_2410_16968/`.

### 1. Linear Coefficient of $\Delta_\sigma(7)$ (`arxiv.tex:528`, proof of Lemma 8)

- **Printed display (`arxiv.tex:528`)**:
  $$\Delta_\sigma(7) = \tfrac{1}{72}(2\sigma^7 - \sigma^6 + 3\sigma^5 + 6\sigma^4 - 11\sigma^3 + 10\sigma^2 - 5\sigma).$$
- **Exact identity**: Unwrapping Equation (5) (`deltaSum1`) and Equation (6) (`deltaSum2`) at
  $w = 7$ (`deltaDev_eq_s1_add_s2_div` / `deltaDev_eq_tildeDelta_div`), the $p = 7$ term is
  $(\sigma^7 - \sigma)(-5\sigma + 7) = -5\sigma^8 + 7\sigma^7 + 5\sigma^2 - 7\sigma$, whereas
  no other term has degree $1$ in $\sigma$. Thus the linear coefficient in $(w+1)(w+2)\Delta_\sigma(7) =
  72\,\Delta_\sigma(7)$ is $-7\sigma$, not $-5\sigma$:
  $$\Delta_\sigma(7) = \tfrac{1}{72}(2\sigma^7 - \sigma^6 + 3\sigma^5 + 6\sigma^4 - 11\sigma^3 + 10\sigma^2 - 7\sigma).$$
- **Formalization**:
  - **Amended exact evaluation**: [`Papers.arxiv_2410_16968.deltaDev_seven_eq`](Papers/arxiv_2410_16968/HorizontalDiff.lean).
  - **Counterexample / disproof**: [`Papers.arxiv_2410_16968.deltaDev_seven_ne_paper_display`](Papers/arxiv_2410_16968/HorizontalDiff.lean),
    showing at the genuine parameters $\sigma = 2, k = 8, w = 7 \le \min\{10, k - 1\}$ that
    `deltaDev 2 7 = 161 / 36` and `deviation 2 8 8 - deviation 2 8 7 = 161 / 36`, whereas the
    printed polynomial evaluates to $163 / 36$.
  - **Downstream preservation**: Because $2\sigma^7 - \sigma^6 + 3\sigma^5 + 6\sigma^4 - 11\sigma^3
    + 10\sigma^2 - 7\sigma > 0$ for all $\sigma \ge 2$, Lemma 8 and all
    downstream results hold unconditionally (`deltaDev_pos_of_le_ten`,
    `deviation_succ_sub_pos_of_le_ten`, `devFormula_pos_of_two_le_le_eleven`).

### 2. Asymptotic Order in Theorem 4 Part `(ii)` (`arxiv.tex:587`)

- **Printed statement (`arxiv.tex:587`)**: For $w_\sigma' \le w \le k$,
  "$\mathcal{DFR}_\sigma(k, w) < 2$ if $w_\sigma' \le w \le k$; in this case $2 - \mathcal{DFR}_\sigma(k, w) = \Theta\!\left(\frac{1}{w\sigma^k}\right)$."
- **Note**: By Lemma 9 (`deltaDev_bigw_bounds`),
  $-\Delta_\sigma(w) = \Theta(\sigma^w / w)$ (`neg_deltaDev_isTheta`) and summing gives
  $-\mathrm{dev}_\sigma(w) = \Theta(\sigma^w / w)$ (`neg_devFormula_bounds`, `neg_devFormula_isTheta`).
  Substituting into Equation (1) (`randDensity_eq_smallW_formula`) yields the baseline density gap
  $$\frac{2}{w + 1} - \mathcal{DR}_\sigma(k, w) = -\frac{\mathrm{dev}_\sigma(w)}{\sigma^{w+k}} = \Theta\!\left(\frac{1}{w\sigma^k}\right).$$
  Because $\mathcal{DFR}_\sigma(k, w) = (w + 1)\,\mathcal{DR}_\sigma(k, w)$, multiplying by $(w + 1)$
  cancels the $1/w$ factor in the denominator, yielding the strictly larger asymptotic order
  $$2 - \mathcal{DFR}_\sigma(k, w) = (w + 1)\!\left(\frac{2}{w + 1} - \mathcal{DR}_\sigma(k, w)\right) = \Theta\!\left(\frac{1}{\sigma^k}\right)$$
  rather than $\Theta(1 / (w\sigma^k))$.
- **Formalization**:
  - **Refutations of the printed bound (standard Lean axioms)**:
    - [`Papers.arxiv_2410_16968.not_densityFactor_gap_le_div_w_pow`](Papers/arxiv_2410_16968/HorizontalAsymptotics.lean) proves
      for every $\sigma \ge 2$ that no threshold $w' \ge 11$ and constant $C > 0$ satisfy
      $2 - \mathcal{DFR}_\sigma(k, w) \le C / (w\sigma^k)$ for all $w' \le w \le k$.
    - [`Papers.arxiv_2410_16968.not_densityFactor_diag_isBigO_div_w_pow`](Papers/arxiv_2410_16968/HorizontalAsymptotics.lean)
      proves along the diagonal $k = w$ that $w \mapsto 2 - \mathcal{DFR}_\sigma(w, w)$ is not
      $O(1 / (w\sigma^w))$ as $w \to \infty$ for any $\sigma \ge 2$.
  - **Amended statements**:
    - Unscaled density gap: [`Papers.arxiv_2410_16968.randDensity_baseline_gap_bounds`](Papers/arxiv_2410_16968/HorizontalAsymptotics.lean)
      proves $\frac{2}{w + 1} - \mathcal{DR}_\sigma(k, w) = \Theta\!\left(\frac{1}{w\sigma^k}\right)$
      on $w_\sigma' \le w \le k$.
    - Density-factor gap and full theorem: [`Papers.arxiv_2410_16968.densityFactor_gap_bounds`](Papers/arxiv_2410_16968/HorizontalAsymptotics.lean)
      and [`Papers.arxiv_2410_16968.horizontal_densityFactor_behavior`](Papers/arxiv_2410_16968/HorizontalAsymptotics.lean)
      establish $\mathcal{DFR}_\sigma(k, w) < 2$ and
      $2 - \mathcal{DFR}_\sigma(k, w) = \Theta(1 / \sigma^k)$ on $w_\sigma' \le w \le k$, together
      with part `(i)` ($\mathcal{DFR}_\sigma(k, w) > 2$ for $2 \le w \le \min\{11, k\}$).
  - **Downstream preservation**: All downstream references to Theorem 4—namely
    Remark 2 / Tables 1 and 2 (sign transition
    at $2$, proved in `HorizontalThresholds.lean`) and Figure 1 (closeness of
    $\mathcal{DR}_\sigma(k, w)$ to $\frac{2}{w+1}$ for $w \le k$)—hold unconditionally and are
    completely formalized.

## Source & Attribution

- **Title**: *Expected Density of Random Minimizers*
- **Author(s)**: Shay Golan, Arseny M. Shur
- **Copyright**: Copyright © 2024 Shay Golan, Arseny M. Shur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.16968 (`arXiv:2410.16968v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled definitions, constructions, lemmas, propositions, theorems, corollaries, remarks, and threshold tables of Shay Golan and Arseny M. Shur, *Expected Density of Random Minimizers* (`arXiv:2410.16968v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

Two statement discrepancies in Section 3.3 of the compiled LaTeX source (`arxiv.tex:528` in the proof of Lemma 8 and `arxiv.tex:587` in part `(ii)` of Theorem 4) are documented in `## Formalization Notes`, accompanied by concrete counterexamples/refutations under standard Lean axioms and amended theorems under which all downstream results hold. The open third-range threshold conjecture from Section 5 is formalized as the explicit predicate `MediumWThresholdConjecture`, and the qualitative bounds illustrated in Figure 1 ($\sigma = 2, k = 5$) are covered by the proved short-window, large-window, and window-monotonicity theorems.

## Module Map

- [`Papers/arxiv_2410_16968.lean`](Papers/arxiv_2410_16968/): top-level umbrella module exporting all 16 paper modules.
- [`Defs.lean`](Papers/arxiv_2410_16968/Defs.lean): Section 1 (`WordLen`, `OrderPerm`, `SamplingScheme`, `minimizerScheme`, `IsGamechanger`, `gamechangerDensity`, `expectedDensityN_minimizer`, `randDensity`, `densityFactor`, trivial `1 / w` lower bound, and `w = 1` evaluations).
- [`GeneralCase.lean`](Papers/arxiv_2410_16968/GeneralCase.lean): Section 2 (`kmerFinset`, `distinctKMers`, `probGamechanger`, Lemma 1, Lemma 2).
- [`Algorithm.lean`](Papers/arxiv_2410_16968/Algorithm.lean): Section 2 remark (`wordLenDigitEquiv`, `rollingShift_kmerAt`) and truncated Weiner prefix-tree state, `descendWeiner`, `ascendWeiner`, `dfsPrefixTree`, `computeRandDensity`, and per-step resource bounds.
- [`WeinerInvariant.lean`](Papers/arxiv_2410_16968/WeinerInvariant.lean): Section 2 truncated suffix-tree invariant `WFTruncState` and upward hard-link search specification (`walkUpHardLink_spec`).
- [`WeinerMatch.lean`](Papers/arxiv_2410_16968/WeinerMatch.lean): Section 2 downward matching specification (`MatchPost`, `matchDown_spec_aux`) and distinct-$k$-mer count updates.
- [`WeinerExtension.lean`](Papers/arxiv_2410_16968/WeinerExtension.lean): Section 2 hard-link caching, invariant extension, and `hitLeaf`/`attach` descent/rollback branches.
- [`WeinerDescent.lean`](Papers/arxiv_2410_16968/WeinerDescent.lean): Section 2 `splitEdge` descent branch and complete single-step `descend_ascend_wf_spec`.
- [`WeinerBounds.lean`](Papers/arxiv_2410_16968/WeinerBounds.lean): Section 2 global $O(w + k)$ space and $O(k\sigma^{w + k})$ time bounds for `dfsPrefixTree` and `computeRandStats`.
- [`WeinerTraversal.lean`](Papers/arxiv_2410_16968/WeinerTraversal.lean): Section 2 global DFS rational correctness (`dfsPrefixTree_prob_eq_sum`, `computeRandDensity_eq_randDensity`) completing Theorem 1 (`compute_rand_spec`).
- [`MajorRuns.lean`](Papers/arxiv_2410_16968/MajorRuns.lean): Section 3 major-run uniqueness (Lemma 3) and repeated-$k$-mer characterization for $w \le k$ (Lemma 4).
- [`SmallWFormula.lean`](Papers/arxiv_2410_16968/SmallWFormula.lean): Section 3.1 deviation split (Equation (1)), $|\mathrm{Rep}|$ and sum formulas (Lemma 5, Lemma 6), closed-form `devFormula` (Proposition 1), and $O(w \log w)$ / $O(w^2)$ divisor-sieve algorithm (Theorem 2).
- [`VerticalBijection.lean`](Papers/arxiv_2410_16968/VerticalBijection.lean): Section 3.2 vertical recurrence (Proposition 2), exponential convergence corollary (Corollary 1), and the gamechanger-preserving bijection $\phi$ (Theorem 3 and Claim 1).
- [`HorizontalDiff.lean`](Papers/arxiv_2410_16968/HorizontalDiff.lean): Section 3.3 horizontal difference $\Delta_\sigma(w)$ (Lemma 7, Equations (5)–(6)), Möbius evaluation (Equation (8)), small-$w$ polynomials (Equation (9), repaired `deltaDev_seven_eq` + counterexample `deltaDev_seven_ne_paper_display`), and positivity for $w \le \min\{10, k - 1\}$ (Lemma 8).
- [`HorizontalAsymptotics.lean`](Papers/arxiv_2410_16968/HorizontalAsymptotics.lean): Section 3.3 asymptotic decomposition (Lemma 9), amended Theorem 4 (`horizontal_densityFactor_behavior`), and refutations `not_densityFactor_gap_le_div_w_pow`, `not_densityFactor_diag_isBigO_div_w_pow`.
- [`HorizontalThresholds.lean`](Papers/arxiv_2410_16968/HorizontalThresholds.lean): Section 3.3 sharp small-alphabet threshold transitions for binary ($w = 17$, Table 1) and decimal ($w = 30$, Table 2) alphabets (Remark 2).
- [`LargeWindow.lean`](Papers/arxiv_2410_16968/LargeWindow.lean): Sections 4–5 universal $\sigma^{-k}$ lower bound, factor-avoidance upper bound, large-$w$ exponential rate (Proposition 3), window monotonicity (Lemma 10), and `MediumWThresholdConjecture`.
- `## Formalization Notes`: detailed mathematical notes, disproofs, and amended statements for the two Section 3.3 discrepancies.

## Key Declarations (`namespace Papers.arxiv_2410_16968`)

- **Section 1 (Definitions & Minimizer Density)**: `WordLen`, `OrderPerm`, `SamplingScheme`, `minimizerScheme`, `IsGamechanger`, `gamechangerDensity`, `expectedDensityN_minimizer`, `tendsto_minimizerDensityN_gamechangerDensity`, `lowerBound_expectedDensityN`, `inv_w_le_of_tendsto_expectedDensityN`, `randDensity`, `densityFactor`, `randDensity_one`, `densityFactor_one`.
- **Section 2 (General Case & Weiner Prefix-Tree Algorithm)**: `kmerFinset`, `distinctKMers`, `distinctKMers_eq_subwordComplexity`, `probGamechanger`, `probGamechanger_eq_of_hasUniqueSuffixKMer`, `probGamechanger_eq_of_suffixRepeated`, `probGamechanger_eq_two_div_succ_of_distinct`, `randDensity_eq_avg_probGamechanger`, `rollingShift_kmerAt`, `dfsPrefixTree_maxSpace_isBigO`, `dfsPrefixTree_totalTime_isBigO`, `computeRandDensity_eq_randDensity`, `compute_rand_spec`.
- **Section 3 & 3.1 (Major Runs & Short-Window Formula)**: `WordLen.majorRun_unique`, `repSet`, `exists_isMajorRun_of_mem_repSet`, `mem_majorRun_of_kmerAt_eq`, `distinctKMers_eq_of_isMajorRun`, `repeated_kmers_spec`, `mem_repSet_iff_exists_isMajorRun`, `deviation`, `randDensity_eq_two_div_add_deviation`, `card_repSet_eq`, `sum_probGamechanger_repSet_eq`, `devFormula`, `deviation_eq_devFormula`, `deviation_indep_k`, `randDensity_eq_smallW_formula`, `computeRandDensitySmallW_eq_randDensity`, `computeRandDensitySmallWOps_indep`, `computeRandDensitySmallWOps_isBigO_mul_log`, `computeRandDensitySmallWOps_isBigO_sq`.
- **Section 3.2 (Vertical Recurrence & Bijection $\phi$)**: `randDensity_succ_k_eq`, `densityFactor_succ_k_eq`, `randDensity_exp_rate_eq`, `densityFactor_exp_rate_eq`, `tendsto_randDensity_atTop_k`, `tendsto_densityFactor_atTop_k`, `phiWord`, `phiWord_isMajorRun`, `phiRep`, `psiRep`, `repSetSuccEquiv`, `phiRep_bijective`, `probGamechanger_phiRep`, `repSet_bijection_spec`, `deviation_succ_k_eq`.
- **Section 3.3 (Horizontal Differences, Asymptotics & Sharp Thresholds)**: `deltaDev`, `deltaSum1`, `deltaSum2`, `deltaDev_eq_s1_add_s2_div`, `card_primitiveWords_fin_eq_moebius_sum`, `deltaDev_seven_eq`, `deltaDev_seven_ne_paper_display`, `deltaDev_pos_of_le_ten`, `deltaDev_bigw_bounds`, `neg_deltaDev_isTheta`, `neg_devFormula_isTheta`, `randDensity_baseline_gap_bounds`, `densityFactor_gap_bounds`, `horizontal_densityFactor_behavior`, `not_densityFactor_gap_le_div_w_pow`, `not_densityFactor_diag_isBigO_div_w_pow`, `densityFactor_binary_threshold`, `densityFactor_decimal_threshold`.
- **Sections 4 & 5 (Large Windows, Monotonicity & Open Conjecture)**: `inv_pow_le_gamechangerDensity`, `inv_pow_le_randDensity`, `gamechangerDensity_le_inv_pow_add_maxAvoids`, `randDensity_le_inv_pow_add_maxAvoids`, `randDensity_bigW_bound`, `randDensity_bigW_isBigO`, `randDensity_bigW_factor_isBigO`, `markedPositions_minimizer_succ_subset`, `randDensity_succ_le`, `randDensity_antitone_w`, `MediumWThresholdConjecture`.

## Shared Library Dependencies

Built on canonical word-combinatorics modules from `PaperLib`:
- `PaperLib.Combinatorics.Words.SubwordComplexity` (`List.subwordComplexity`, `List.subwordSet`)
- `PaperLib.Combinatorics.Words.PrimitiveCount` (`List.primCount`, `List.primitiveWords`, `List.card_primitiveWords_eq_primCount`, `List.sum_card_primitiveWords_divisors`)
- `PaperLib.Combinatorics.Words.Runs` (`List.slice`, `List.IsRun`, `List.IsMajorRun`, `List.majorRun_unique`)
- `PaperLib.Combinatorics.Words.AvoidanceBounds` (`List.avoidsWordCount`, `List.maxAvoidsWordCount`, `List.maxAvoidsWordCount_le_rubinchikShur`)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2410_16968
lake exe axioms --module Papers.arxiv_2410_16968
```
