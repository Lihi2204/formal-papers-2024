# Regularized Unconstrained Weakly Submodular Maximization (`arXiv:2408.04620v1`)

Lean 4 (`v4.36.0`) formalization of Yanhui Zhu, Samik Basu, and A. Pavan,
*Regularized Unconstrained Weakly Submodular Maximization* (`arXiv:2408.04620v1`).

## Scope Summary

All sound definitions, algorithmic models, query-complexity bounds, and positive results of
`arXiv:2408.04620v1` are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms:

- **Proved in full generality (`γ ∈ (0, 1]`)**: Definitions 1–3 (`def:sub`, `def:weak-sub`,
  `def:approximate`), equivalence of `1`-weak submodularity and submodularity, weighted directed
  vertex cover submodularity/monotonicity (`main.tex:1264-1270`), **Theorem 11**
  (`th:modified-roi`, including `O(n^2)` value-query complexity), **Lemma 9** (`lem:time`,
  `O((n / ε) log (n / (γ * ε)))` value-query complexity), **Claim 5** (`claim:cost-St`), and the
  abstract Case-2 algebraic inequalities (`CaseAnalysis.lean`).
- **Proved in full for monotone submodular functions (`γ = 1`)**: **Theorem 1**
  (`th:unconstrained`) and **Theorem 10** (`th:unconstrained-approx`, for any `δ ≥ 0`), proved
  unconditionally for every valid execution of Algorithm 1 (`UP`) via a repaired marginal-gain
  recurrence that accounts for line-18 evictions (`SubmodularUP.lean`).
- **Refuted for weakly submodular functions (`γ < 1`)**: **Theorem 1** (`th:unconstrained`),
  **Theorem 10** (`th:unconstrained-approx`, both `δ > 0` and `δ = 0`), **Lemma 2**
  (`lem:marginal-gain`), **Lemma 3** (`lem:f-Si`), and **Lemma 8** (`lem:unconstrained-h_St`) do
  not hold as stated for general `γ`-weakly submodular functions (`γ < 1`). Each is disproved
  unconditionally under all standing hypotheses of the paper on a concrete 6-element instance
  (`γ = 1/2`, `ε = 1/10`) across **all** tie-breaking executions of Algorithm 1. Downstream weakly
  submodular `UP` claims that depend on refuted Lemma 2 / Lemma 3 are omitted. In addition, literal
  Lemma 2 (`γ = 1`, line-18 eviction) and unrestricted Corollary 7 (`γ = 1`, omitted line-1086
  hypothesis) are refuted by small submodular/modular counterexamples.

## Source & Attribution

- **Title**: *Regularized Unconstrained Weakly Submodular Maximization*
- **Author(s)**: Yanhui Zhu, Samik Basu, A. Pavan
- **Copyright**: Copyright © 2024 Yanhui Zhu, Samik Basu, A. Pavan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.04620v1 (`arXiv:2408.04620v1`, staged TMLR-style preprint TeX); related CIKM 2024 proceedings DOI: https://doi.org/10.1145/3627673.3679651 (listed on arXiv; not present in the staged preprint TeX)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

All refutations below are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), satisfy all standing and local hypotheses of `arXiv:2408.04620v1`
(jointly witnessed by `Papers.arxiv_2408_04620.ce6_standing_hypotheses_witness`), include an
explicit execution-existence witness via `upAlg_isUPExecution`, and hold universally across every
tie-breaking execution `IsUPExecution` of Algorithm 1:

- **Theorem 1 (`th:unconstrained`, `main.tex:825-830`, `arXiv:2408.04620v1`)**: disproved by
  `Papers.arxiv_2408_04620.not_theorem_unconstrained` (6-element instance with exact
  submodularity ratio `γ = 1/2`, `ε = 1/10`, `f(OPT) = 35000`, `c(OPT) = 241`; every execution of
  Algorithm 1 outputs `{0}` with profit `9910 < 11224.55 < γ(1 - ε) f(OPT) - c(OPT) - A / (γ(1 - ε))`).
- **Theorem 10 (`th:unconstrained-approx`, `main.tex:1172-1180`, `arXiv:2408.04620v1`)**: disproved
  for strict noise `δ = 1/10 > 0` (with tight `|f(S) - g(S)| = δ` everywhere) by
  `Papers.arxiv_2408_04620.not_theorem_unconstrained_approx`, and for `δ = 0` by
  `Papers.arxiv_2408_04620.not_theorem_unconstrained_approx_zero`.
- **Lemma 2 (`lem:marginal-gain`, `main.tex:886-892`, `arXiv:2408.04620v1`)**: disproved for weakly
  submodular `f` (`γ = 1/2`) by `Papers.arxiv_2408_04620.not_lemma_marginal_gain`, and disproved
  in its literal form even for monotone submodular `f` (`γ = 1`, `ε = 9/10`) by
  `Papers.arxiv_2408_04620.not_lemma_marginal_gain_submodular`.
- **Lemma 3 (`lem:f-Si`, `main.tex:913-921`, `arXiv:2408.04620v1`)**: disproved (with the intended
  product index `c(v_s)`) for weakly submodular `f` (`γ = 1/2`) by
  `Papers.arxiv_2408_04620.not_lemma_f_Si`.
- **Lemma 8 (`lem:unconstrained-h_St`, `main.tex:1107-1115`, `arXiv:2408.04620v1`)**: disproved under
  Case 2.2 (`t = 2`) for weakly submodular `f` (`γ = 1/2`) by
  `Papers.arxiv_2408_04620.not_lemma_unconstrained_h_St`.
- **Corollary 7 (`col:lower-opt`, `main.tex:1075-1082`, `arXiv:2408.04620v1`)** (unrestricted literal
  statement without the proof's line-1086 case-split hypothesis): disproved even for a modular
  function (`γ = 1`, `ε = 1/10`) by `Papers.arxiv_2408_04620.not_corollary_lower_opt_unrestricted`.

Downstream results not formalized (depend on refuted `lem:marginal-gain`, `lem:f-Si`, and
`th:unconstrained` for weakly submodular `UP`): the weakly submodular `UP` specializations of
Claim 4 (`claim:single-cost`, `main.tex:1001-1004`), Lemma 6 (`lem:h-upper-bound`,
`main.tex:1024-1032`), and Corollary 7 (`col:lower-opt`, `main.tex:1075-1082`). Their underlying
abstract algebraic inequalities are proved in `CaseAnalysis.lean` and instantiate cleanly for
Modified ROI (`ModifiedROI.lean`) and for submodular `UP` (`SubmodularUP.lean`).

## Formalization Notes

1. **Lazy priority-queue keys and line-7 pruning under weak submodularity (`main.tex:769-795, 825-830, 886-921, 1107-1115, 1172-1180`, `arXiv:2408.04620v1`)**:
   Algorithm 1 (`alg:up`) maintains stale upper-bound keys in a priority queue and permanently
   discards elements whose recorded key drops to `≤ γ` at line 7. The proof of Lemma 2
   (`main.tex:899`) and Case 1 (`main.tex:941, 947`) implicitly uses diminishing returns
   (`f(u | S_ℓ) ≤ f(u | S_u)`), which holds for submodular functions (`γ = 1`) but can fail when
   `γ < 1`. In the 6-element instance of `Counterexamples.lean` (`γ = 1/2`, `ε = 1/10`, whose
   standing hypotheses and execution existence are jointly witnessed by
   `Papers.arxiv_2408_04620.ce6_standing_hypotheses_witness`), selecting element `0` temporarily
   lowers the marginal gains of elements `2, 3 ∈ OPT` to `0`, causing line 7 to permanently
   discard them; later adding element `1` restores `f` only at huge cost `35000`, so every
   execution returns `{0}` with profit `9910`, far below the claimed bounds of Theorem 1
   (`Papers.arxiv_2408_04620.not_theorem_unconstrained`), Theorem 10
   (`Papers.arxiv_2408_04620.not_theorem_unconstrained_approx` and
   `Papers.arxiv_2408_04620.not_theorem_unconstrained_approx_zero`), Lemma 2
   (`Papers.arxiv_2408_04620.not_lemma_marginal_gain`), Lemma 3
   (`Papers.arxiv_2408_04620.not_lemma_f_Si`), and Lemma 8
   (`Papers.arxiv_2408_04620.not_lemma_unconstrained_h_St`).
2. **Line-18 eviction in literal Lemma 2 even for submodular `f` (`main.tex:790, 886-892`, `arXiv:2408.04620v1`)**:
   In Algorithm 1, elements whose evaluation counter `u(v)` exceeds `(log (n / (γ * ε))) / ε` are
   permanently evicted from the priority queue before the algorithm terminates. On the 4-element
   weighted-coverage submodular instance (`γ = 1`, `ε = 9/10`) in `CounterexamplesSubmodular.lean`,
   element `2 ∈ OPT` is evicted after two failed evaluations, causing the third accepted step to
   violate literal Lemma 2 (`20 < 41.5`, proved in
   `Papers.arxiv_2408_04620.not_lemma_marginal_gain_submodular`). In `SubmodularUP.lean`, we
   repair the per-step recurrence (`up_marginal_gain_approx_submodular`) by tracking evicted
   elements via exponential decay `(1 - ε)^k < ε / n` and using contraction parameter `1 - ε^2`,
   recovering the exact stated bounds of both Theorem 1 (`theorem_unconstrained_submodular`) and
   Theorem 10 (`theorem_unconstrained_approx_submodular`) for all monotone normalized submodular
   functions (`γ = 1`).
3. **Omitted case-split hypothesis in Corollary 7 (`main.tex:1075-1102`, `arXiv:2408.04620v1`)**:
   The statement of Corollary 7 (`col:lower-opt`) asserts `f(OPT) - f(S_j) ≥ c(OPT) / (γ(1 - ε))`
   for all `j ∈ [1, t - 1]` under Case 2.2 alone, whereas its proof (`main.tex:1086-1090`) assumes
   that `S_j` has not already met the target profit bound. The 3-element modular counterexample in
   `CounterexamplesSubmodular.lean`
   (`Papers.arxiv_2408_04620.not_corollary_lower_opt_unrestricted`) shows that the line-1086
   hypothesis is necessary; `CaseAnalysis.lean` (`lower_opt_of_h_upper_bound`) formalizes the
   repaired statement (also covering `j = 0`, needed when `t = 1` in Case 2.2).
4. **Minor notation notes in `main.tex`**:
   - In Lemma 3 (`main.tex:919`), the product writes `c(v_i)` instead of `c(v_s)`; both
     `CaseAnalysis.lean` (`product_recurrence_bound`) and `Counterexamples.lean` (`not_lemma_f_Si`)
     use the intended index `c(v_s)`.
   - In Case 1 (`main.tex:955`), the prose writes `ε ≤ log (1 + ε)` (reversed); the required decay
     inequality `(1 - ε)^k < (γ * ε) / n` follows directly from `1 - ε ≤ exp (-ε)` and is proved
     cleanly in `AlgorithmUP.lean` (`one_sub_pow_lt_of_gt_upEvalLimit`).
   - Section `\appendix` at `main.tex:1384` is empty in the staged TeX source; the appendix proof
     of Theorem 10 is referenced in prose (`main.tex:1182`) but omitted from the compiled source.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2408_04620/Defs.lean` | Definitions 1–3, `γ = 1` equivalence, modular cost, profit, `logRegTerm`, directed vertex cover |
| `Papers/arxiv_2408_04620/CaseAnalysis.lean` | AM-GM product-sum bound, Claim 5, abstract Claim 4 / Lemma 6 / Corollary 7, `case2_approx_bound` |
| `Papers/arxiv_2408_04620/ModifiedROI.lean` | Modified ROI (`modifiedROI`, `modifiedROIQuery`), **Theorem 11** (`th:modified-roi`), `γ = 1/2` witness |
| `Papers/arxiv_2408_04620/AlgorithmUP.lean` | Algorithm 1 relational semantics `IsUPExecution`, `UPInvariant`, **Claim 5**, strict-max step lemmas |
| `Papers/arxiv_2408_04620/AlgorithmUPQuery.lean` | Executable `upAlg`, `FreeM (ValueQuery α ℝ)` program `upQuery`, **Lemma 9** (`lem:time`) |
| `Papers/arxiv_2408_04620/SubmodularUP.lean` | Repaired `γ = 1` recurrence, **Theorem 1** & **Theorem 10** for submodular `f`, vertex-cover witness |
| `Papers/arxiv_2408_04620/Counterexamples.lean` | 6-element `γ = 1/2` witness and refutations of Theorems 1 and 10 and Lemmas 2, 3, 8 |
| `Papers/arxiv_2408_04620/CounterexamplesSubmodular.lean` | 4-element `γ = 1` refutation of literal Lemma 2; 3-element modular refutation of Corollary 7 |

## Statement Mapping

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2408_04620` | Status |
| :--- | :--- | :--- |
| Def. 1 (`def:sub`, L732–739) | `IsSubmodular`, `isSubmodular_iff_diminishing_returns` | Proved (reuses `CslibFrontier`) |
| Def. 2 (`def:weak-sub`, L742–750) | `IsWeaklySubmodular`, `isWeaklySubmodular_one_iff_isSubmodular` | Proved |
| Def. 3 (`def:approximate`, L752–756) | `IsDeltaApprox` | Proved |
| Alg. 1 (`alg:up`, L769–795) | `IsUPExecution`, `upAlg`, `upQuery`, `upAlg_isUPExecution` | Proved |
| Thm. 1 (`th:unconstrained`, L825–830) | `not_theorem_unconstrained` (`γ < 1`); `theorem_unconstrained_submodular` (`γ = 1`) | Refuted (`γ < 1`) / Proved (`γ = 1`) |
| Lem. 2 (`lem:marginal-gain`, L886–892) | `not_lemma_marginal_gain`, `not_lemma_marginal_gain_submodular`; repaired `up_marginal_gain_approx_submodular` | Refuted / Repaired (`γ = 1`) |
| Lem. 3 (`lem:f-Si`, L913–921) | `not_lemma_f_Si`; abstract `product_recurrence_bound` | Refuted (`γ < 1`) |
| Claim 4 (`claim:single-cost`, L1001–1004) | Abstract `single_cost_le_of_marginal_gain` | Downstream of refuted (`γ < 1`) |
| Claim 5 (`claim:cost-St`, L1008–1011) | `up_claim_cost_St`, `claim_cost_St_strict` | Proved |
| Lem. 6 (`lem:h-upper-bound`, L1024–1032) | Abstract `h_upper_bound_abstract` | Downstream of refuted (`γ < 1`) |
| Cor. 7 (`col:lower-opt`, L1075–1082) | `not_corollary_lower_opt_unrestricted`; repaired `lower_opt_of_h_upper_bound` | Refuted (unrestricted) / Repaired |
| Lem. 8 (`lem:unconstrained-h_St`, L1107–1115) | `not_lemma_unconstrained_h_St`; abstract `case2_approx_bound` | Refuted (`γ < 1`) |
| Lem. 9 (`lem:time`, L1158–1163) | `lemma_time`, `countQueries_upQuery_le` | Proved |
| Thm. 10 (`th:unconstrained-approx`, L1172–1180) | `not_theorem_unconstrained_approx` (`γ < 1`); `theorem_unconstrained_approx_submodular` (`γ = 1`) | Refuted (`γ < 1`) / Proved (`γ = 1`) |
| Thm. 11 (`th:modified-roi`, L1196–1200) | `theorem_modified_roi`, `theorem_modified_roi_query`, `theorem_modified_roi_witness` | Proved |
| Directed Vertex Cover (L1264–1270) | `directedVertexCover`, `isSubmodular_directedVertexCover`, `monotone_directedVertexCover` | Proved |

## Upstream Library Reuse

- `CslibFrontier.Algorithms.Lean.Submodular.Basic`: `IsSubmodular`, `marginalGain`, `modularSum`,
  `weightedCoverage`, `isSubmodular_iff_marginalGain_le`, `IsSubmodular.sub_le_sum_marginalGain_sdiff`,
  `isSubmodular_modularSum`, `monotone_modularSum`, `isSubmodular_weightedCoverage`,
  `monotone_weightedCoverage`.
- `CslibFrontier.Algorithms.Lean.Query.Submodular.ValueQuery`: `ValueQuery`, `ValueQuery.ask`,
  `ValueQuery.oracleOf`.
- `Cslib.Algorithms.Lean.Query.FreeM`: `FreeM`, `FreeM.eval`, `FreeM.countQueries`.
