# Efficient Computation of Periods and Covers Using Sampling (`arXiv:2407.18216`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thierry Lecroq and Francesco Pio Marino,
*Efficient Computation of Periods and Covers Using Sampling* (`arXiv:2407.18216`), proved
unconditionally under standard Lean axioms. All formalizable definitions, lemmas, observations,
algorithms, and worked string examples from Sections 2–5 of `main.tex`
are formalized and verified in `namespace Papers.arxiv_2407_18216` (the empirical C / `SMART`
execution-time measurements in Section 6, `main.tex:1338-1422`, are experimental benchmarks outside
formal theorem scope).

## Source & Attribution

- **Title**: *Efficient Computation of Periods and Covers Using Sampling*
- **Author(s)**: Thierry Lecroq, Francesco Pio Marino
- **Copyright**: Copyright © 2024 Thierry Lecroq, Francesco Pio Marino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.18216 (`arXiv:2407.18216v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization builds directly on upstream combinatorics-on-words and string-matching libraries:

- **`CslibFrontier.Algorithms.Lean.KMP.Basic`**: `IsProperBorderLen`, `IsPeriod`, `maxBorderLen`,
  `minPeriod`, `borderLen`, `borderChain`, border-period duality
  (`isProperBorderLen_iff_isPeriod`, `minPeriod_add_maxBorderLen`), and recursive border
  transitivity/restriction (`IsProperBorderLen.trans`, `IsProperBorderLen.to_take`).
- **`CslibFrontier.Algorithms.Lean.KMP.Search`**: linear-time KMP failure-table construction
  (`computePrefix`, `getElem_computePrefix`, `computePrefix_eq_ofFn`) and exact pattern matching
  (`kmpMatchesList`, `mem_kmpMatchesList_iff`, `pairwise_lt_kmpMatchesList`,
  `kmpMatchesList_eq_filter_range`).
- **`Mathlib.Data.List.PeriodicityLemma`**: `List.HasPeriod` and the Fine–Wilf Periodicity Lemma
  (`List.HasPeriod.gcd`), bridged to `IsPeriod` via `isPeriod_iff_hasPeriod`.

## Module Overview

- `Papers/arxiv_2407_18216/Defs.lean`: Core string definitions (`IsBorder`, `longestBorder`,
  `iterBorder`, `borderArray`, `occPositions`, `IsCover`, `IsSuperprimitive`, `IsQuasiperiodic`,
  `IsShortestCover`, `coverReach`, `isCovering`, `shortestCover`), `CDS` primitives (`posSample`,
  `posSampleChar`, `cds`, `cdsChar`, `trailingNonPivot`, `prefixSums`), and their semantic API.
- `Papers/arxiv_2407_18216/SamplingPeriod.lean`: Lemmas 1–3, Observation 1, arbitrary-alphabet
  `CDS` border necessity (`cds_border_of_isProperBorderLen`), binary-alphabet sufficiency
  (`isProperBorderLen_of_cds_binary`), binary same-endpoint period formula
  (`minPeriod_eq_sum_cds_of_same_endpoints`), repaired Lemma 3 (`isBorder_auav_iff`,
  `longestBorder_auav`, `longestBorder_auav_eq_nil`), computable `borderCDS`, `periodCDS`,
  `borderCDSBinary`, `periodCDSBinary` algorithms with correctness and iteration bounds, worked
  examples, and formalization-note counterexamples.
- `Papers/arxiv_2407_18216/CoverCDS.lean`: Cover boundary, transitivity, border inheritance,
  iterated-border covering characterization, Fine–Wilf periodic border reduction, prefix-`CDS`
  invariance, computable `bordersCDS` and `shortestCoverCDS` algorithms with full correctness
  theorems, worked examples, superprimitive witness, and Figure 5 counterexample.
- `Papers/arxiv_2407_18216.lean`: Top-level entry module re-exporting all three submodules.

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2407_18216.*`) |
| :--- | :--- |
| §2 Preliminaries: borders, periods, duality (`L809-816`) | `IsBorder`, `longestBorder`, `isBorder_iff_isProperBorderLen`, `isPeriod_iff_exists_border`, `length_eq_minPeriod_add_longestBorder` |
| §2 Preliminaries: positions, covers, shortest cover, superprimitive (`L832-842`) | `occPositions`, `IsCover`, `IsCover.boundary_occPositions`, `IsSuperprimitive`, `IsQuasiperiodic`, `IsShortestCover`, `isShortestCover_unique`, `shortestCover`, `shortestCover_spec` |
| §3 Position sampling $\dot{x}$, `CDS` $\bar{x}$, DNA example (`L852-860`) | `posSample`, `posSampleChar`, `cds`, `cdsChar`, `getElem_cds`, `example_dna_cds` |
| §3.1 Border array $\mathrm{border}_x$, $\mathrm{per}(x) = m - \mathrm{border}_x[m]$, Fig. 1 (`L877-945`) | `borderArray`, `borderArray_getElem_zero`, `borderArray_getElem_of_pos`, `minPeriod_eq_length_sub_borderArray`, `example_abaababaaba_period_cds` |
| §3.2 Iterated borders $\mathrm{Border}^i(x)$, cover characterization, periodic reduction, example (`L954-999`) | `iterBorder`, `isCover_iterBorder_iff`, `mod_sub_eq_of_border_periodic`, `periodic_border_reduction`, `example_abaababaaba_shortest_cover` |
| §4 Lemma 1 (`\label{lemma-sum-right}`, `L1056-1072`) | `posSampleChar_add_sum_Icc_cds`, `lemma_sum_right` |
| §4 Lemma 2 (`\label{lemma-sum-left}`, `L1076-1092`) | `posSampleChar_sub_sum_Icc_cds`, `lemma_sum_left` |
| §4 Observation 1 (`\label{obs1}`, `L1094-1099`) | `sum_window_eq_of_isPeriod`, `obs_period_window_sum` |
| §4 Binary same-endpoint period theorem & Fig. 2 (`L1101-1121`) | `minPeriod_eq_sum_cds_of_same_endpoints`, `example_abaababaaba_period_cds` |
| §4 Lemma 3 (`\label{lemma-border}`, `L1125-1131`, repaired; see Notes) | `isBorder_auav_iff`, `longestBorder_auav`, `longestBorder_auav_eq_nil`, `lemma_border_literal_v'_counterexample`, `lemma_border_literal_longest_counterexample`, `lemma_border_empty_counterexample` |
| §4 Binary general `CDS` period & Fig. 3 (`L1133-1158`) | `isProperBorderLen_of_cds_binary`, `borderCDSBinary`, `periodCDSBinary`, `borderCDSBinary_eq_maxBorderLen`, `borderCDSSteps_le`, `example_abbababbabb_period_cds` |
| §4 General `CDS` period algorithms `periodCDS`/`borderCDS`, Fig. 4 (`L1160-1230`, corrected; see Notes) | `cds_border_of_isProperBorderLen`, `borderCDS`, `periodCDS`, `borderCDS_eq_maxBorderLen`, `periodCDS_eq_minPeriod`, `borderCDS_literal_early_return_counterexample` |
| §4 Non-periodic borders via `CDS`, `bordersCDS`, Fig. 5 (`L1232-1273`, corrected; see Notes) | `trailingNonPivot_take_of_isProperBorderLen`, `posSampleChar_take_eq_take`, `shrinkMbar_spec`, `bordersCDS`, `bordersCDS_spec`, `bordersCDS_literal_formula_counterexample` |
| §5 Shortest cover from `CDS` (`L1275-1287`) | `isCovering_occPositions_iff`, `shortestCoverScan`, `shortestCoverCDS`, `shortestCoverCDS_spec`, `example_abaababaaba_shortest_cover`, `example_abacaba_superprimitive` |

## Formalization Notes

During formalization against `main.tex` (`arXiv:2407.18216`), four
minor statement and pseudocode discrepancies were identified, witnessed by compiling counterexamples
under standard Lean axioms, and repaired so that all downstream period and cover theorems hold in
full generality:

1. **Lemma 3 (`\label{lemma-border}`, `main.tex:1125-1131`)**:
   The literal wording states that the longest border of $a u a v$ ($v = b^k$) is $u' v'$, where
   $u' = \mathrm{Border}(a u a)$ is the longest border of $a u a$ followed by $v' = b^{k'}$ with
   $k \le k'$. Three clarifications are required:
   - The trailing factor of the border is $v = b^k$, not $v' = b^{k'}$: on $x = \texttt{abbbabbbabb}$
     ($a u a = \texttt{abbbabbba}$, $v = \texttt{bb}$, $k = 2$), the longest border
     $u' = \mathrm{Border}(a u a) = \texttt{abbba}$ is followed by $v' = \texttt{bbb}$ ($k' = 3 > 2$),
     yet $u' v' = \texttt{abbbabbb}$ is not a border of $x$, while $\mathrm{Border}(x) = u' v = \texttt{abbbabb}$
     (witnessed by `Papers.arxiv_2407_18216.lemma_border_literal_v'_counterexample`).
   - $u'$ must be the longest border of $a u a$ *among those followed by $b^k$*, rather than the
     unconditional longest border $\mathrm{Border}(a u a)$: on Figure 3's own string
     $x = \texttt{abbababbabb}$ ($k = 2$), $\mathrm{Border}(a u a) = \texttt{abba}$ is followed only
     by $b^1$, whereas $\mathrm{Border}(x) = \texttt{abb} = \texttt{a} \cdot b^2$ uses the shorter
     border $u' = \texttt{a}$ (witnessed by
     `Papers.arxiv_2407_18216.lemma_border_literal_longest_counterexample`).
   - When no non-empty proper border of $a u a$ is followed by $b^k$ (for instance
     $x = \texttt{ababbb}$, $k = 3$), $\mathrm{Border}(x) = \varepsilon$ (witnessed by
     `Papers.arxiv_2407_18216.lemma_border_empty_counterexample`).

   The repaired characterization is proved in `isBorder_auav_iff`, `longestBorder_auav`, and
   `longestBorder_auav_eq_nil` (for arbitrary $u \in \Sigma^*$ and $a \ne b$).

2. **Figure 4 pseudocode (`periodCDS` and `borderCDS`, `main.tex:1164-1200`)**:
   - In `periodCDS` (`main.tex:1170-1172`), computing $\dot{x}$ loops $i$ from $1$ to $\bar{m}$
     (accessing $\bar{x}[\bar{m}]$ out of bounds; the valid upper bound is $\bar{m} - 1$, and
     $\bar{m} = 0$ corresponds to a borderless string with $\mathrm{per}(x) = m$, proved in
     `maxBorderLen_eq_zero_of_cdsChar_nil`).
   - In `borderCDS` (`main.tex:1198`), `return (0, -1)` is indented inside the outer `while i > -1`
     loop, contradicting the prose description (`main.tex:1217`) that continues checking shorter
     candidates when naive verification fails. On the ternary string $x = \texttt{abacada}$, the
     first candidate fails verification so the literal early return outputs `(0, -1)` and misses
     the valid border $\texttt{a}$ of length $1$ (witnessed by
     `Papers.arxiv_2407_18216.borderCDS_literal_early_return_counterexample`). Moving the
     fallback return outside the loop yields `borderCDS` and `periodCDS`, proved exact over any
     alphabet `[DecidableEq α]` in `borderCDS_eq_maxBorderLen` and `periodCDS_eq_minPeriod`.

3. **Figure 5 pseudocode (`bordersCDS`, `main.tex:1239-1267`)**:
   - Line 1246 initializes the cumulative-sum loop at $i = 0$ (referencing $\dot{x}[-1]$ on line
     1247 instead of starting at $i = 1$).
   - Line 1255 writes `b ← M - b + M mod (M - i)` (using the `CDS` border index $i$ instead of the
     string border length $b$ and fixed $M$ instead of current prefix length $m$) and line 1261
     writes `m ← i` instead of `m ← b`. On $x = \texttt{abababababa}$ ($M = 11$, $b = 9$, $i = 4$),
     $M - b + M \bmod (M - i) = 6$ is not a border of $x$, whereas $m - b + m \bmod (m - b) = 3$
     is the shortest cover length (witnessed by
     `Papers.arxiv_2407_18216.bordersCDS_literal_formula_counterexample`).

   Using the corrected update `b ← (m - b) + m % (m - b)` when $m < 2b$ and `m ← b` yields
   `bordersCDS`, proved to enumerate strictly decreasing non-empty proper borders preserving the
   shortest cover in `bordersCDS_spec`, and feeding `shortestCoverCDS_spec`.

4. **Section 3.2 shortest-cover and periodic-reduction conventions (`main.tex:961-967`)**:
   - For superprimitive strings, the only cover is $\mathrm{Border}^0(x) = x$, so allowing $j = 0$
     in `isCover_iterBorder_iff` covers both quasiperiodic and superprimitive strings uniformly.
   - In `main.tex:965`, the formula $\ell = n - \ell + m \bmod (n - \ell)$ mixes the full length
     $m$ with the prefix length $n$; `mod_sub_eq_of_border_periodic` applies Mathlib's Fine–Wilf
     Periodicity Lemma (`List.HasPeriod.gcd`) to prove that whenever $x[0..n-1]$ is a border of $x$
     with $\ell = |\mathrm{Border}(x[0..n-1])| > m/2$, $m \bmod (n - \ell) = n \bmod (n - \ell)$
     holds automatically.
