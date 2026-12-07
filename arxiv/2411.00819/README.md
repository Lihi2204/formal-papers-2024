# A Bellman-Ford Algorithm for the Path-Length-Weighted Distance in Graphs (`arXiv:2411.00819`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of R. Arnau, J. M. Calabuig, L. M. García Raffi, E. A. Sánchez Pérez, and S. Sanjuan, *"A Bellman-Ford algorithm for the path-length-weighted distance in graphs"* (`arXiv:2411.00819v1`, DOI: `10.3390/math12162590`).

## Source & Attribution

- **Title**: *A Bellman-Ford algorithm for the path-length-weighted distance in graphs*
- **Author(s)**: R. Arnau, J. M. Calabuig, L. M. García Raffi, E. A. Sánchez Pérez, S. Sanjuan
- **Copyright**: Copyright © 2024 R. Arnau, J. M. Calabuig, L. M. García Raffi, E. A. Sánchez Pérez, S. Sanjuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.00819v1 (`arXiv:2411.00819v1`); DOI: https://doi.org/10.3390/math12162590
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all definitions, propositions, algorithmic invariants, special cases, and worked examples from the compiled TeX source (`main.tex`, `arXiv:2411.00819v1`) under standard Lean axioms, building on `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`), `Cslib.Foundations.Relation.Defs` (`Relation.Acyclic`), `CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity` (`Digraph.IsDipath`), and `CslibFrontier.Algorithms.Lean.BellmanFord.Basic` (`Cslib.Algorithms.Lean.BellmanFord.IsShortestDist`).

Every formalizable claim in the source paper is proved, with five statement/pseudocode discrepancies documented in `## Formalization Notes` below, each accompanied by a compiling counterexample theorem and sharp repaired theorem under standard Lean axioms. Note that three external PNG figures referenced in Section 5 (`figures/tree/...`, `figures/centred2/...`, `figures/separated2/...`, `main.tex:486-543`) are absent from the arXiv TeX source; all qualitative mathematical claims stated in Section 5 prose (tree distance inversion, `W_t = 1/t²` vs. `W_t = 1/t` distance shrinkage, and disconnected-graph handling without component decomposition) are proved in `Examples.lean` and `Algorithm.lean`.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2411_00819.lean` | Top-level package barrel exporting all five submodules. |
| `Papers/arxiv_2411_00819/Defs.lean` | Extended quasi-metrics (`IsExtendedQuasiMetric`), directed walks (`Walk`), acyclicity and `Digraph.IsDipath` bridges, path-length-weighted distance (`plwDist`), extended quasi-metric proof (`isExtendedQuasiMetric_plwDist`), constant-weight reduction to `Cslib.Algorithms.Lean.BellmanFord`, and inverse-power weights (`invPowWeight`, `invLengthWeight`). |
| `Papers/arxiv_2411_00819/Pareto.lean` | Concatenation operation `⊞` (`boxplus`, `boxplusPaper`), path Pareto preorder `≼` (`pathLe`), Proposition 3.2 (`proposition_filter_path`) and its left-concatenation Remark (`proposition_filter_path_left`), path Pareto front (`pathPareto`), and tuple Pareto filter (`paretoFilter`). |
| `Papers/arxiv_2411_00819/Algorithm.lean` | Extension operation `⊕` (`oplus`), Bellman–Ford-type path-length-weighted algorithm (`bellmanFordPLW`), loop invariants (`iterState_sound`, `iterState_complete`, `top_zero_mem_iterState_iff`), main correctness theorem (`bellmanFordPLW_eq_plwDist`), disconnected-graph corollary, and literal Algorithm 1 queue-update counterexample (`alg1Literal_ne_plwDist_counterexample`). |
| `Papers/arxiv_2411_00819/SpecialCases.lean` | Section 6 inverse-power results: `k > 1` counterexamples (`proposition_pareto2_counterexample`, `proposition_pareto3_counterexample`, `condition3Edge_not_imp_condition3`), exact `k = 1` propositions and Remarks, sharp `k ≥ 1` repairs, Equations (6.1), (6.2), (6.4), and optimality of sharpened Pareto fronts `𝒫_1*` and `𝒫_2*`. |
| `Papers/arxiv_2411_00819/Examples.lean` | Worked verification of Example 3.1 (`example31_bellman_principle_fails`, `example31_bellmanFordPLW_eq`), Section 5 qualitative phenomena (`tree_longer_path_closer`, `totalDist_invSquare_lt_invLength`), Section 6 example (`example5_pathPareto_eq`, `example5_pathPareto1_eq`, `example5_plwDist_0_6`), and non-degenerate joint non-vacuity witness (`condition3_nonvacuity_witness`). |

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2411_00819` |
| :--- | :--- |
| Extended quasi-metric (Section 1, `main.tex:145-150`) | `IsExtendedQuasiMetric`, `isExtendedQuasiMetric_plwDist` |
| Paths, `l(P)`, `s(P)`, `d(P)`, `d_φ(a, b)` (Section 2, `main.tex:190-208`) | `Walk`, `Walk.length`, `Walk.weightSum`, `Walk.totalDist`, `Walk.append`, `plwDist` |
| Eq. (3.1) `⊞` (`main.tex:231`) | `boxplus`, `boxplusPaper`, `boxplus_totalDist`, `boxplusPaper_eq_boxplus_of_weight_eq_one`, `boxplusPaper_ne_totalDist_counterexample` |
| Example 3.1 (`main.tex:238-263`) | `example31Graph`, `example31_bellman_principle_fails`, `example31_bellmanFordPLW_eq` |
| Eq. (3.2)–(3.3) `≼`, `𝒫*(a, b)` (`main.tex:272-280`) | `pathLe`, `pathPareto`, `pathParetoLiteral`, `totalDist_le_of_pathLe`, `plwDist_eq_iInf_pathPareto`, `pathParetoLiteral_empty_on_diamond` |
| Proposition 3.2 & Remark (`main.tex:290-315`) | `proposition_filter_path`, `proposition_filter_path_left` |
| Eq. (4.1) `⊕` & tuple filter `𝒫*(D_j)` (`main.tex:332, 373-376`) | `oplus`, `oplus_eq_cons`, `tupleLe`, `paretoFilter`, `exists_mem_paretoFilter_le`, `top_zero_not_mem_paretoFilter` |
| Section 4 Steps (1)–(5) & Algorithm 1 (`main.tex:342-469`) | `bellmanFordPLW`, `iterState_sound`, `iterState_complete`, `bellmanFordPLW_eq_plwDist`, `alg1Literal`, `alg1Literal_ne_plwDist_counterexample` |
| Section 5 qualitative properties (`main.tex:481-545`) | `tree_longer_path_closer`, `totalDist_invSquare_lt_invLength`, `bellmanFordPLW_eq_top_of_isEmpty` |
| Constant weights & Bellman–Ford (Section 6, `main.tex:551`) | `plwDist_const_weights`, `plwDist_const_weights_eq_bellmanFord` |
| Proposition 6.1 & Remark (`main.tex:557-587, 599-600`) | `proposition_pareto2_counterexample`, `proposition_pareto2_k_eq_one`, `proposition_pareto2_k_eq_one_left`, `proposition_pareto2_repaired`, `proposition_pareto2_repaired_left` |
| Proposition 6.2 & Remark (`main.tex:590-600`) | `proposition_pareto3_counterexample`, `proposition_pareto3_k_eq_one`, `proposition_pareto3_k_eq_one_left`, `proposition_pareto3_repaired`, `proposition_pareto3_repaired_left` |
| Orders `≼_R^1, ≼_R^2, ≼^1, ≼^2`, Equations (6.1)–(6.5), `𝒫_1*, 𝒫_2*` (`main.tex:603-645`) | `pathLe1R`, `pathLe2R`, `pathLe1`, `pathLe2`, `Condition2`, `Condition2Edge`, `Condition3`, `Condition3Edge`, `condition2_of_condition2Edge`, `condition3_of_condition3Edge_k_eq_one`, `condition3Edge_not_imp_condition3`, `pareto1_append_mono_of_condition2_k_eq_one`, `pareto1_append_mono_of_condition2Edge`, `pareto2_append_mono_of_condition3`, `iInf_append_eq_iInf_pathPareto1_of_condition2Edge`, `iInf_append_eq_iInf_pathPareto2_of_condition3` |
| Section 6 worked example (`main.tex:654-683`) | `example5Graph`, `example5_paths_metrics`, `example5_pathPareto_eq`, `example5_pathPareto1_eq`, `example5_plwDist_0_6` |

## Formalization Notes

During formalization of `arXiv:2411.00819v1` (`main.tex`), we identified five statement/pseudocode discrepancies and clarified their sharp hypotheses; every discrepancy is accompanied by a compiling counterexample and a sharp repaired theorem proved under standard Lean axioms.

1. **Proposition 6.1 (`main.tex:557-587`, `arXiv:2411.00819v1`) for `k > 1`**:
   The proof at `main.tex:567-568` substitutes `s(P) = n · d(P)` and `s(R) = r · d(R)`, which holds for `k = 1` rather than `s(P) = n^k · d(P)` for general `k ≥ 1`. Consequently, the literal statement fails for every real `k > 1`: on a 4-vertex acyclic digraph with positive edge weights (`P = (0, 1, 2)` of edge weights `2^{k-1}`, `P' = (0, 2)` of weight `1`, `R = (2, 3)` of weight `1`), one has `l(P) = 2 ≥ 1 = l(P')` and `d(P) = d(P') = d(R) = 1`, yet `d(P ⊔ R) = (2^k + 1)/3^k > 2/2^k = d(P' ⊔ R)` (`Papers.arxiv_2411_00819.proposition_pareto2_counterexample`).
   - *Sharp repairs*: The literal statement holds verbatim for `k = 1` (`Papers.arxiv_2411_00819.proposition_pareto2_k_eq_one`), and for all `k ≥ 1` once `d` is replaced in the hypotheses by the mean edge weight `s(P) / l(P)` (`Papers.arxiv_2411_00819.proposition_pareto2_repaired`). Moreover, under the consecutive-edge monotonicity condition Eq. (6.2) (`Condition2Edge`), the sharpened Pareto front `𝒫_1*` still preserves optimal extensions for **all** `k ≥ 1` (`Papers.arxiv_2411_00819.pareto1_append_mono_of_condition2Edge` and `Papers.arxiv_2411_00819.iInf_append_eq_iInf_pathPareto1_of_condition2Edge`).

2. **Proposition 6.2 (`main.tex:590-594`, `arXiv:2411.00819v1`) and Section 6 Item 2 edge-condition implication (`main.tex:640`) for `k > 1`**:
   - For every real `k > 1`, the literal statement of Proposition 6.2 fails on a 6-vertex acyclic digraph with positive edge weights (`P = (0, 2)`, `P' = (0, 1, 2)`, `R = (2, 3, 4, 5)` with `d(P) = d(P') = d(R) = 1`), giving `d(P ⊔ R) = (1 + 3^k)/4^k > (2^k + 3^k)/5^k = d(P' ⊔ R)` (`Papers.arxiv_2411_00819.proposition_pareto3_counterexample`). It holds verbatim at `k = 1` (`Papers.arxiv_2411_00819.proposition_pareto3_k_eq_one`) and for all `k ≥ 1` when `d(R) ≤ d(P)` is strengthened to `meanEdgeWeight φ R ≤ d(P)` (`Papers.arxiv_2411_00819.proposition_pareto3_repaired`).
   - Similarly, the statement at `main.tex:640` that `φ(a, b) ≥ φ(b, c)` implies Eq. (6.4) (`d(P) ≥ φ(b, c)`) holds at `k = 1` for positive-length walks (`Papers.arxiv_2411_00819.condition3_of_condition3Edge_k_eq_one`), but fails for every `k > 1` even on a 4-vertex unit-weight chain where `d((0, 1, 2)) = 2 / 2^k < 1 = φ(2, 3)` (`Papers.arxiv_2411_00819.condition3Edge_not_imp_condition3`). Whenever Eq. (6.4) itself holds, the Pareto front `𝒫_2*` preserves optimal extensions for **all** `k ≥ 1` (`Papers.arxiv_2411_00819.pareto2_append_mono_of_condition3` and `Papers.arxiv_2411_00819.iInf_append_eq_iInf_pathPareto2_of_condition3`).

3. **Algorithm 1 queue-update line (`main.tex:458`, `arXiv:2411.00819v1`)**:
   In the prose description of Section 4 (`main.tex:350-429`), Steps (2)–(3) repeat over all paths of length at most `m` until `m` exceeds the maximum path length, which is fully sound and complete (`Papers.arxiv_2411_00819.bellmanFordPLW_eq_plwDist`). In the Algorithm 1 pseudocode (`main.tex:458`), however, the active-vertex update `Q ← {v_i ∈ V \ Q : (∞, 0) ∉ D[v_i]}` excludes vertices that were already in `Q` during the previous round even when their Pareto sets `D[v_i]` just improved. On a 5-vertex acyclic digraph (`4 → 3 → 2 → 1 → 0` of weight `1` with shortcut `2 → 0` of weight `100` and `W_t = 1/t`), this drops vertex `2` from `Q` after round 2, so after `n = 4` iterations `alg1Literal` returns `34` at vertex `4` instead of `d_φ(4, 0) = 1` (`Papers.arxiv_2411_00819.alg1Literal_ne_plwDist_counterexample`). Note that `alg1LiteralStep` models synchronous relaxation over `Q`, which matches in-place execution of Algorithm 1 when `Q` is traversed with vertex `2` before vertex `1`. Replacing `V \ Q` with `V` (matching Section 4 Steps (1)–(5)) yields exactness on every finite acyclic digraph.

4. **Equation (3.1) (`main.tex:231`, `arXiv:2411.00819v1`)**:
   The first summand of `(d(R), l(R)) ⊞ (d(P), l(P))` writes `W_{l(P)+l(R)} · d(R)` instead of `(W_{l(P)+l(R)} / W_{l(R)}) · d(R)`. The two formulas coincide whenever `W_{l(R)} = 1` (including single-edge extensions under `W_t = 1 / t`, `Papers.arxiv_2411_00819.boxplusPaper_eq_boxplus_of_weight_eq_one`), while for `l(R) = 2` on a unit-weight chain under `W_t = 1 / t`, `boxplusPaper` yields `2 / 3 ≠ 1 = d(R ⊔ P)` (`Papers.arxiv_2411_00819.boxplusPaper_ne_totalDist_counterexample`). The corrected operation `boxplus` satisfies `(d(R), l(R)) ⊞ (d(P), l(P)) = (d(R ⊔ P), l(R ⊔ P))` (`Papers.arxiv_2411_00819.boxplus_totalDist`).

5. **Tie-breaking in Equation (3.3) (`main.tex:279`, `arXiv:2411.00819v1`)**:
   Because two distinct paths `P ≠ P'` can have identical `(s(P), l(P))`, the relation `P ≼ Q` on walks is a preorder rather than a partial order, so filtering by `P' ≼ P ∧ P' ≠ P` empties the front on a symmetric 4-vertex unit-weight diamond (`Papers.arxiv_2411_00819.pathParetoLiteral_empty_on_diamond`). Using strict dominance `P' ≼ P ∧ ¬(P ≼ P')` (`pathPareto`) on walks — or the paper's own tuple filter `𝒫*(D_j)` (`paretoFilter`, `main.tex:373`), where `tupleLe` is antisymmetric — avoids mutual elimination and preserves `d_φ(a, b)` (`Papers.arxiv_2411_00819.plwDist_eq_iInf_pathPareto`).
