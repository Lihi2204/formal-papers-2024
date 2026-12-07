# Secure Distributed Matrix Multiplication with Precomputation (`arXiv:2405.06121v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Secure Distributed Matrix Multiplication with Precomputation* (`arXiv:2405.06121v3`), verified entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Proportional Collusion Threshold Without Precomputation (Section 4.1)

- **Source location**: `main.tex`, Section 4.1 (line 484), `arXiv:2405.06121v3`.
- **Published statement**:
  > Note that $\mathsf{GASP}_{\mathrm{big}}$ in the setting with no precomputation is such that $N_{\mathrm{big}} = 2KL + 2T - 1$. If $T = \delta N$, then $N_{\mathrm{big}} = \frac{2KL - 1}{1 - 2\delta}$. This means that $\delta \leq \frac{1}{2}$.
- **Note**:
  For positive parameters $1 \le K, L$ and $K \le T$, we have $2KL - 1 \ge 1 > 0$, so $(1 - 2\delta)N_{\mathrm{big}} = 2KL - 1$ forces the strict bound $\delta < \frac{1}{2}$ rather than $\delta \le \frac{1}{2}$ (matching Theorem 5 at `main.tex:516`, which assumes $\delta \in [0, \frac{1}{2})$). In particular, $\delta = \frac{1}{2}$ cannot satisfy $T = \delta N_{\mathrm{big}}$ (`Papers.arxiv_2405_06121.collusionTolerance_noPrecomp`, `Papers.arxiv_2405_06121.collusionTolerance_noPrecomp_half_false` in `Papers/arxiv-2405.06121/Complexity.lean`).

### 2. Shortened $\mathsf{PoleGap}$ Comparison in Table 2 (Section 6)

- **Source location**: `main.tex`, Section 6, Table 2 (`tab:comparison`, line 981), `arXiv:2405.06121v3`.
- **Published statement**:
  > $\mathsf{PoleGap}$ (shortened, both orientations): $N^{\mathrm{pre}} = KL + \min\{M + mT - 1,\ \frac{KL + \varepsilon m}{2} + 2T - 1 - \varepsilon\}$, $\varepsilon = 1$ if $K, L$ odd and $0$ else; Compare with $B$: $\ge B$.
- **Note**:
  When $\min\{K, L\} = 1$, the literal Table 2 expression can drop below $B = 2M + T - 1$; for instance, at $(K, L, T) = (1, 5, 2)$ ($T \ge 2$), the formula gives $5 + \min\{6, 5\} = 10 < 11 = B$ (`Papers.arxiv_2405_06121.pg_ge_benchmark_counterexample_152` in `Papers/arxiv-2405.06121/Comparison.lean`). The comparison holds uniformly for all $2 \le K, L$ and $1 \le T$ (`Papers.arxiv_2405_06121.pg_ge_benchmark`).

## Source & Attribution

- **Title**: *Secure Distributed Matrix Multiplication with Precomputation*
- **Author(s)**: Ryann Cartor, Rafael G. L. D'Oliveira, Salim El Rouayheb, Daniel Heinlein, David Karpuk, Freeman Slaughter, Alex Sprintson
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2405.06121 (`arXiv:2405.06121v3`); arXiv cs.IT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every definition, motivating example, lemma, proposition, theorem, and corollary in the compiled LaTeX source (`main.tex` and included TeX files `degreetable.tex`, `example_degree_tables.tex`, `graphs.tex`, `graph_data.tex`, `arXiv:2405.06121v3`) is formalized under **standard Lean axioms**:

1. **Foundations, Polynomial Codes, and $\mathsf{GASP}_r$ (`Papers/arxiv-2405.06121/Defs.lean`)**:
   - Polynomial supports (`polySupport`), discrete real-endpoint intervals `[x:y]` (`intRange`), prefix intervals `[n]` (`natPrefix`), and affine sumsets `a + B + c · D` (`affineSumset`) (Definitions 1–2, Section 1.3).
   - Outer-product information and random masking polynomial matrices $f_I, f_R, f, g_I, g_R, g$ and product $h = f \cdot g$ (`encodePolyA`, `encodePolyB`, `prodPoly`), degree-table decodability and $T$-security conditions (`IsValidDegreeTable`, `IsValidPrecompDegreeTable`), exact submatrix coefficient recovery (`prodPoly_coeff_redBlock` and `prodPoly_sub_precomp_coeff_redBlock`), and precomputation support reduction (`prodPoly_sub_precomp_support_subset`) (Section 2).
   - Definition of $\mathsf{GASP}_r$ (`gaspAlphaI`, `gaspBetaI`, `gaspBetaR`, `gaspAlphaR`, `gaspPrecompServers`, `gaspNoPrecompServers`, `symmGaspPrecompServers`), proof that $\mathsf{GASP}_r$ satisfies all degree-table decodability and $T$-security conditions for `1 ≤ r ≤ K` (`gasp_isValidDegreeTable`), and motivating `(4, 4, 4)` non-precomputation example (`example_KLT4_noPrecomp`) (Sections 2.3 and 3).

2. **Server Counts for $\mathsf{GASP}_r$, $\mathsf{GASP}_{\mathrm{small}}$, and $\mathsf{GASP}_{\mathrm{big}}$ (`Papers/arxiv-2405.06121/GaspPrecomp.lean`)**:
   - Exact precomputation server count $N_r^{\mathrm{pre}}$ for $\mathsf{GASP}_r$ (`gaspPrecompServers_eq`, Theorem 1 / `thm:GasprServers1`).
   - Motivating parameter comparisons (`example_KLT4_precomp`, `example_KL4_T11_precomp`, `example_KL3_T5_precomp`, Sections 2.3 and 3.4).
   - Closed-form expressions for $N_{\mathrm{small}}^{\mathrm{pre}}$ and $\widehat{N}_{\mathrm{small}}^{\mathrm{pre}}$ (`gaspSmallPrecompServers_eq`, `symmGaspSmallPrecompServers_eq`, Section 3.2) and for $N_{\mathrm{big}}^{\mathrm{pre}}$ and $\widehat{N}_{\mathrm{big}}^{\mathrm{pre}}$ (`gaspBigPrecompServers_eq`, `symmGaspBigPrecompServers_of_min_eq_one`, `symmGaspBigPrecompServers_of_le_min`, `symmGaspBigPrecompServers_of_max_le`, Section 3.3).
   - Regime comparison between $\widehat{N}_{\mathrm{small}}^{\mathrm{pre}}$ and $\widehat{N}_{\mathrm{big}}^{\mathrm{pre}}$ (`comparison_gaspBig_gaspSmall_part1`, `comparison_gaspBig_gaspSmall_part2`, `comparison_gaspBig_gaspSmall_part3`, Theorem 2 / `thm:comparison_Gbig_Gsmall_new`).

3. **Degree-Table Lower Bounds and Sharp Optimality (`Papers/arxiv-2405.06121/ServerBounds.lean`)**:
   - Uses the integer sumset lower bound (`Finset.card_add_ge_of_nonempty` in `PaperLib.Combinatorics.IntegerSumset.Affine`) and Freiman–Tao–Vu arithmetic-progression equality characterization (`Finset.card_add_eq_iff_same_step_arithProg` in `PaperLib.Combinatorics.Additive.LinearSumsetBound`, Appendix Lemma / `lem:sumset`).
   - Three lower bounds on $N^{\mathrm{pre}}$ (`precompBound_one`, `precompBound_two`, `precompBound_three`, `precompBound_three_le_one`, `precompBound_one_le_three_at_one`, `precompTheorem3LowerBound_le`, Theorem 3 / `thm:PrecompBound`).
   - Sharp optimality characterization for $\widehat{N}_{\mathrm{small}}^{\mathrm{pre}}$ (`optimalityGap`, `optimalityGap_iff`, Theorem 4 / `thm:OptimalityGap`) together with the sharpness witness at $(K, L, T) = (3, 3, 2)$ (`optimalityGap_not_achieved_332`).

4. **Collusion Tolerance and Asymptotic Time Complexity (`Papers/arxiv-2405.06121/Complexity.lean`)**:
   - Exact server-count formula (`gaspNoPrecompServers_big_eq_of_le`) and uniform upper bounds (`gaspNoPrecompServers_big_le`, `gaspBigPrecompServers_le_sq`) connecting Section 4.1–4.2 directly to `gaspNoPrecompServers`, `gaspBigPrecompServers`, and `symmGaspBigPrecompServers`.
   - Proportional collusion identities $T = \delta N$ showing strictly $\delta < 1/2$ without precomputation (`collusionTolerance_noPrecomp`, `collusionTolerance_noPrecomp_half_false`) versus any $\delta \in [0, 1)$ with precomputation (`collusionTolerance_symm_withPrecomp`, `collusionTolerance_withPrecomp`), illustrated by the `60%` collusion witness at `(2, 2, 9)` (`collusionTolerance_withPrecomp_sixty_percent`, Section 4.1).
   - Outer-product SDMM complexity model (`SDMMComplexitySetting`, instantiated via `canonicalSDMMSetting` and joint non-vacuity witnesses `exists_complexity_noPrecomp_witness` and `exists_complexity_withPrecomp_witness`), asymptotic total time complexity $\mathcal{O}(n^{\max\{\varepsilon + \omega - \varepsilon\omega, 2 + 3\varepsilon\}})$ without precomputation (`complexity_noPrecomp_isBigO`, Theorem 5 / `thm:complexity_no_precomp`) with optimal complexity $\mathcal{O}(n^{5 - \frac{12}{\omega + 2}})$ (`complexity_noPrecomp_optimal_isBigO`, `optimal_complexity_noPrecomp_exponent`, and $\mathcal{O}(n^{2.6})$ at $\omega = 3$ in `complexity_noPrecomp_omega3_isBigO`, Corollary 1), and $\mathcal{O}(n^{\max\{\varepsilon + \omega - \varepsilon\omega, 2 + 2\varepsilon\}})$ with precomputation (`complexity_withPrecomp_isBigO`, Theorem 6 / `thm:complexity_with_precomp`) with optimal complexity $\mathcal{O}(n^{4 - \frac{6}{\omega + 1}})$ (`complexity_withPrecomp_optimal_isBigO`, `optimal_complexity_withPrecomp_exponent`, and $\mathcal{O}(n^{2.5})$ at $\omega = 3$ in `complexity_withPrecomp_omega3_isBigO`, Corollary 2).

5. **$\mathsf{GRASP}$ Codes, $(4, L, 4)$ Construction, and Converse (`Papers/arxiv-2405.06121/Grasp.lean`)**:
   - Difference-disjoint characterization (`diffDisjoint`, `diffDisjoint_iff_injOn_add`, `diffDisjoint_iff_card_add_eq`), gap sequences (`gapSeq`, `gapSet`), and all three $\mathsf{GRASP}$ constructions (Definition 3 / `def:GRASP`): common-interval (`graspCommonBetaR`, `graspCommon_isValidDegreeTable`, `graspCommon_prodPoly_coeff_redBlock`, `graspCommon_precompServerCount`), split (`graspSplitOrient_isValidDegreeTable`, `graspSplitOrient_eq_commonInterval`, `graspSplitOrientPrecompServers_eq`, `graspSplitPrecompServers_eq` for Eq. `(12)` / `eq:split_count`), and unified (`graspUnified_isValidDegreeTable`, `graspUnified_eq_gasp_at_K`).
   - Explicit $(4, L, 4)$ $\mathsf{GRASP}$ family (`grasp4L4_isValidDegreeTable`, `grasp4L4_precompServerCount` giving `5L + 7` for `L ≥ 2`, Theorem 7 / `thm:grasp4L4`), Figure 4 (`tab:GRASP_examples2`) examples `(3, 4, 4)` and `(4, 4, 4)` (`example_GRASP_344`, `example_GRASP_444`), superiority over every $\mathsf{GASP}_r$ in both orientations for `L ≥ 3` vs. `L = 2` (`grasp4L4_beats_gasp`, `grasp4L4_L2_worse`), admissible integer degree tables (`IsAdmissibleTable`, `admissiblePrecompServers`, equivalence with `IsValidPrecompDegreeTable`), and the `5L + 5` converse (`grasp4L4_lowerBound_admissible`, `grasp4L4_lowerBound`, Theorem 8 / `thm:4L4Npre`).

6. **Difference-Disjoint Span Theory and $s^*(4, L)$ (`Papers/arxiv-2405.06121/Span.lean`)**:
   - Optimal admissible server count $N_{\mathrm{int}}^*(K, L, T)$ (`minPrecompServers`, `exists_minPrecompServers_admissible`, lower bounds `minPrecompServers_ge_bound_one..three`, $(4, L, 4)$ window `minPrecompServers_4_L_4_bounds`, and general large-$T$ window `minPrecompServers_window`), translation normalization `normalizeFinset`, pair span `finsetPairSpan`, and minimum span $s^*(K, L)$ (`minSpan`, `exists_minSpan_normalized`).
   - Upper and lower bounds on $s^*(K, L)$ (`span_bounds`, `nat_div_two_eq_ceil_half`, `splitPair_diffDisjoint`, Lemma 1 / `lem:span_bounds`), general span construction (`span_construction`, `minPrecompServers_le_span`, `grasp4L_commonInterval_precompServerCount`, Theorem 9 / `thm:span`).
   - De Bruijn's iterated mixed-radix interval tiling lemma (`deBruijn_interval_tiling`, Lemma 2 / `lem:deBruijn`, instantiating `Finset.IsRangeAddDirectSum.deBruijn_mixedRadix` from `PaperLib.Combinatorics.DirectSumBlock.MixedRadix`) and exact determination `s^*(4, 2) = 4` and `s^*(4, L) = 2L + 1` for `L ≥ 3` (`span_four_two`, `span_four_ge_three`, `span_four`, Theorem 10 / `thm:span_four`).

7. **Monotonicity, Crossovers, and Literature Comparison (`Papers/arxiv-2405.06121/Comparison.lean`)**:
   - Positive-part formula (`gaspPrecompServers_posPart_eq`), monotonicity/antitonicity in chain length $r$ (`gaspPrecompServers_mono_of_le`, `gaspPrecompServers_antimono_of_gt`), endpoint optimality (`gaspPrecompServers_min_eq_endpoints`, `symmGaspPrecompServers_min_eq_endpoints`), intermediate-$r$ optimality without precomputation (`example_KL4_noPrecomp_intermediate`), and precomputation ties (`example_KL4_precomp_ties_and_T11`, Section 3.4).
   - Exhaustive $\widehat{N}_{\mathrm{big}}^{\mathrm{pre}}$ (`symmGaspBigPrecompServers_eq_exhaustive`), benchmark `B` (`gaspBenchmark`, `gaspBenchmark_eq`), crossover thresholds `t_1, t_2` (`crossoverThreshold`, `gasp_crossover_trichotomy_iff`, `gasp_crossover_square`), large-$T$ separation between the span construction and all $\mathsf{GASP}_r$ codes (`gaspBenchmark_largeT_eq`, `sigmaUpperBound_vs_gasp`, `span_vs_gasp`, `commonInterval_lt_benchmark_iff`, `minSpan_vs_gasp`, Theorem 11 / `thm:span_vs_gasp`), and Table 2 (`tab:comparison`) comparisons (`graspSplit_table_formula`, `graspSplit_square_savings`, `graspSplit_square_lt_benchmark`, `graspSplit_not_better_small`, `cat_ge_benchmark_add_two`, `pg_ge_benchmark`, `pg_ge_benchmark_counterexample_152`, `cartesian_gt_benchmark`, `projectiveLine_eq_benchmark`, `graspUnified_endpoints_eq_benchmark`, `graspUnified_le_benchmark`, Section 6).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2405.06121.lean` | Top-level module re-exporting all formalization components |
| `Papers/arxiv-2405.06121/Defs.lean` | Notation, polynomial codes, degree tables, and $\mathsf{GASP}_r$ definitions |
| `Papers/arxiv-2405.06121/GaspPrecomp.lean` | Theorem 1, Section 2.3 examples, $\mathsf{GASP}_{\mathrm{small}}/\mathsf{GASP}_{\mathrm{big}}$ formulas, and Theorem 2 |
| `Papers/arxiv-2405.06121/ServerBounds.lean` | Theorem 3 lower bounds and Theorem 4 optimality characterization & sharpness witness |
| `Papers/arxiv-2405.06121/Complexity.lean` | Section 4.1 collusion tolerance, Section 4.2 complexity setting, Theorems 5–6, Corollaries 1–2, and witnesses |
| `Papers/arxiv-2405.06121/Grasp.lean` | Definition 3 ($\mathsf{GRASP}$ variants), Theorems 7–8 (`5L + 7` vs. `5L + 5`), Figure 4 examples, and admissible tables |
| `Papers/arxiv-2405.06121/Span.lean` | Minimum span $s^*(K, L)$, Lemma 1 (`lem:span_bounds`), Theorem 9 (`thm:span`), Lemma 2 (`lem:deBruijn`), and Theorem 10 (`s^*(4, L)`) |
| `Papers/arxiv-2405.06121/Comparison.lean` | Chain-length monotonicity, benchmark `B`, crossovers `t_1, t_2`, Theorem 11 (`thm:span_vs_gasp`), and Table 2 comparisons |
| `PaperLib/Combinatorics/DirectSumBlock/MixedRadix.lean` | Reusable iterated mixed-radix de Bruijn interval tiling (`Finset.IsRangeAddDirectSum.deBruijn_mixedRadix`) |
