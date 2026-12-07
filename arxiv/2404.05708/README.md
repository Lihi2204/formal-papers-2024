# Walking Your Frog Fast in 4 LoC (`arXiv:2404.05708`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Walking Your Frog Fast in 4 LoC*
- **Author(s)**: Nis Meinert
- **Copyright**: Copyright © 2024 Nis Meinert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.05708 (`arXiv:2404.05708v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical definitions, properties, algorithms, and theorems of Nis Meinert, *Walking Your Frog Fast in 4 LoC* (`arXiv:2404.05708v1`), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Continuous & discrete Fréchet distance (Section 2)**: continuous Fréchet distance $\delta_{\mathrm{F}}$, domination of the Hausdorff distance (`Metric.hausdorffDist`), pseudometric axioms (including the triangle inequality for both $\delta_{\mathrm{F}}$ and $\delta_{\mathrm{dF}}$), polygonal curves in normed spaces, and the Eiter–Mannila (1994) approximation bounds $\delta_{\mathrm{F}}(p, q) \le \delta_{\mathrm{dF}}(p, q) \le \delta_{\mathrm{F}}(p, q) + \max\{\varepsilon_p, \varepsilon_q\}$.
- **Iterative, branchless, linear-memory Fréchet algorithms & Theorem 1 (Sections 2–3)**: Algorithm 1 (`alg:vanilla`, both polymorphic `Option`-memoized and literal `-1`-sentinel real-valued versions), Algorithm 2 (`alg:fast`, the 4-line scan/fold algorithm), Algorithm 3 (`alg:no_recursion`), Algorithm 4 (`alg:inplace`), and Algorithm 5 (`alg:linear`), proved equivalent to the variational minimum over all discrete couplings (`Coupling`). Theorem 1 (`thm:fast`) is formalized with functional correctness, exact $\mathcal{O}(PQ)$ / $\mathcal{O}(D'PQ)$ time bounds via `Cslib.Algorithms.Lean.TimeM`, and $\mathcal{O}(Q)$ linear working memory via row-streaming state (`StreamState`).
- **Repetition invariance & batched evaluation (Section 4)**: invariance of $\delta_{\mathrm{dF}}$ under duplicating consecutive vertices (`stutterCurve`) and terminal padding (`padCurve`), proving correctness of padded batched SIMD/SIMT evaluation (`frechetFastBatch_eq`). Empirical CPU/GPU wall-clock measurements and plots (Figures 1–2, Section 4 & Appendix C) are hardware experiments rather than mathematical claims and are outside formal proof scope.
- **Scan, Fold, DTW, and Levenshtein distance (Appendices A–B)**: left scan and fold (`alg:scan`, `alg:fold`), variational and algorithmic correctness plus $\mathcal{O}(D'PQ)$ complexity of the 4-line DTW algorithm (Algorithm 6), a concrete witness that DTW fails the triangle inequality, and the Levenshtein algorithm (Algorithm 7, `alg:levenshtein`) connected directly to `Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit` and `isLeast_editDist` (following Algorithm 2's `[...]_Q` indexing to extract the final `Fin.last n` scalar entry in Algorithms 6 and 7, where `main.tex:542` omits the closing `]_Q` and `main.tex:569` omits `[...]_Q`, and addressing the 1-based ramp offset in `## Formalization Notes` below).

All public declarations live in `namespace Papers.arxiv_2404_05708` and are re-exported by `Papers.arxiv_2404_05708`.

## Modules & Source Correspondence

| Source item (`main.tex`) | Module | Key Lean declaration(s) |
| :--- | :--- | :--- |
| Continuous $\delta_{\mathrm{F}}$, $\delta_{\mathrm{H}} \le \delta_{\mathrm{F}}$, pseudometric (`L175–187`) | `ContinuousFrechet.lean` | `Reparametrization`, `continuousFrechetDist`, `hausdorffDist_le_continuousFrechetDist`, `continuousFrechetDist_triangle` |
| Eiter–Mannila bound $\delta_{\mathrm{F}} \le \delta_{\mathrm{dF}} \le \delta_{\mathrm{F}} + \max\{\varepsilon_p, \varepsilon_q\}$ (`L202–205`) | `ContinuousFrechet.lean` | `polygonalCurve`, `maxEdgeLength`, `continuousFrechetDist_le_discreteFrechetDist`, `discreteFrechetDist_le_continuousFrechetDist_add_max` |
| Discrete couplings, Eq. (1) (`eq:dynprogprob`), pseudometric, prefix optimality (`L201, L294–301`) | `Coupling.lean` | `Coupling`, `dpMatrix`, `discreteFrechetDist`, `isLeast_discreteFrechetDist`, `dpMatrix_eq_discreteFrechetDist_prefix`, `discreteFrechetDist_triangle` |
| Algorithm 1 (`alg:vanilla`, `L207–236`) | `FastFrechet.lean` | `frechetVanillaMemo`, `frechetVanillaMemo_eq_discreteFrechetDist`, `frechetVanillaSentinel`, `frechetVanillaSentinel_eq_discreteFrechetDist` |
| Theorem 1 (`thm:fast`) & Algorithm 2 (`alg:fast`, `L265–289`) | `FastFrechet.lean` | `frechetMaxMin`, `frechetNext`, `frechetFast`, `frechetFast_eq_discreteFrechetDist`, `isLeast_frechetFast`, `frechetFastTimed_ret`, `frechetFastTimed_time`, `frechetFastTimed_time_precomputed_le`, `frechetFastTimed_time_lazy_le`, `frechetFastStream_ret`, `frechetFastStream_peakSpace` |
| Algorithm 3 (`alg:no_recursion`, `L308–334`) | `FastFrechet.lean` | `frechetNoRecursionTable`, `frechetNoRecursion`, `frechetNoRecursionTable_eq_dpMatrix`, `frechetNoRecursionTable_eq_prefix`, `frechetNoRecursion_eq_discreteFrechetDist`, `frechetNoRecursionTimed_ret`, `frechetNoRecursionTimed_time_le` |
| Algorithm 4 (`alg:inplace`, `L340–357`) | `FastFrechet.lean` | `frechetInplaceTable`, `frechetInplace`, `frechetInplaceTable_eq_dpMatrix`, `frechetInplace_eq_discreteFrechetDist` |
| Algorithm 5 (`alg:linear`, `L364–383`) | `FastFrechet.lean` | `frechetLinearStep`, `frechetLinear`, `frechetLinearStep_eq_frechetNext`, `frechetLinear_eq_frechetFast`, `frechetLinear_eq_discreteFrechetDist` |
| Repetition/padding invariance & batched evaluation (`L394`, Footnote 1) | `Coupling.lean`, `FastFrechet.lean` | `stutterCurve`, `padCurve`, `discreteFrechetDist_stutter_left`, `discreteFrechetDist_pad_left`, `frechetFastBatch`, `frechetFastBatch_eq` |
| Scan & Fold (`alg:scan`, `alg:fold`, `L480–519`) | `ScanFold.lean` | `scan`, `scan₁`, `fold`, `fold₁`, `scan_zero`, `scan_succ`, `scan_last`, `ofFn_scan`, `fold_eq_list_foldl`, `scan_eq_vector_scanl` |
| Algorithm 6 (DTW) & non-metricity (`L188, L528–545`) | `DtwLevenshtein.lean` | `dtwDP`, `dtwDist`, `isLeast_dtwDist`, `dtwMin`, `dtwNext`, `dtwFast`, `dtwFast_eq_dtwDist`, `isLeast_dtwFast`, `dtwFastTimed_ret`, `dtwFastTimed_time_lazy_le`, `dtw_not_triangle_inequality` |
| Algorithm 7 (`alg:levenshtein`, `L551–572`) | `DtwLevenshtein.lean` | `iversonMatrix`, `levenshteinMin`, `levenshteinNext`, `levenshteinFast`, `levenshteinFast_eq_editDist`, `isLeast_levenshteinFast`, `levenshteinFastLiteral`, `levenshteinFastLiteral_eq_succ_editDist`, `levenshteinFastLiteral_counterexample` |

### Upstream Library Reuse

- **`Mathlib`**: `Matrix`, `EuclideanSpace`, `Metric.hausdorffDist`, `unitInterval`, `List.Vector.scanl`, `IsLeast`.
- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM` (`TimeM`, `TimeM.tick`, `TimeM.ret`, `TimeM.time`) for formal operation-count complexity analysis of Algorithms 2, 3, and 6.
- **`CslibFrontier`**: `Cslib.Algorithms.Lean.EditDistance` (`Costs.unit`, `EditOp`, `EditScript`, `editDist`, `isLeast_editDist`) from `CslibFrontier.Algorithms.Lean.EditDistance.Basic` for canonical Levenshtein edit distance and edit-script optimality.

## Formalization Notes

1. **1-based index ramp offset in Algorithm 7 (`alg:levenshtein`, `main.tex:551-572`, `arXiv:2404.05708v1`)**:
   In `alg:levenshtein` (`main.tex:565-569`), the pseudocode initializes the boundary index vectors with 1-based ramps $\iota_{1 \ldots Q} = [1, \dots, Q]$ and $\iota_{2 \ldots P} = [2, \dots, P]$ rather than the 0-based ramps $[0, \dots, Q - 1]$ and $[1, \dots, P - 1]$ corresponding to the Wagner–Fischer boundary values $L_{0, j-1} = j - 1$ and $L_{i-1, 0} = i - 1$. Under these literal 1-based ramps (`Papers.arxiv_2404_05708.levenshteinFastLiteral`), every intermediate row entry is shifted upward by $+1$, so the final output is uniformly `editDist Costs.unit (List.ofFn p) (List.ofFn q) + 1` rather than the Levenshtein distance:
   - Universal shift & disproof (standard Lean axioms): `Papers.arxiv_2404_05708.levenshteinFastLiteral_eq_succ_editDist` and `Papers.arxiv_2404_05708.levenshteinFastLiteral_ne_editDist`.
   - Concrete witness: `Papers.arxiv_2404_05708.levenshteinFastLiteral_counterexample` verifies that for `p = q = ![0, 1]` the literal algorithm outputs `1` while the Levenshtein distance is `0`, and for `u = ![0, 1, 2]` vs `v = ![0, 2, 1]` it outputs `3` while the Levenshtein distance is `2`.
   - Sharp repair: replacing the two index vectors with 0-based `[0, ..., Q - 1]` and `[1, ..., P - 1]` (`Papers.arxiv_2404_05708.levenshteinFast`) restores exact agreement with the Levenshtein distance for all nonempty sequences (`Papers.arxiv_2404_05708.levenshteinFast_eq_editDist` and `Papers.arxiv_2404_05708.isLeast_levenshteinFast`).
