# Enhanced Deterministic Approximation Algorithm for Non-monotone Submodular Maximization under Knapsack Constraint with Linear Query Complexity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Canh V. Pham, *Enhanced Deterministic Approximation Algorithm for Non-monotone Submodular Maximization under Knapsack Constraint with Linear Query Complexity* (`arXiv:2405.12252`), in `namespace Papers.arxiv_2405_12252`.

## Source & Attribution

- **Title**: *Enhanced Deterministic Approximation Algorithm for Non-monotone Submodular Maximization under Knapsack Constraint with Linear Query Complexity*
- **Author(s)**: Canh V. Pham
- **Copyright**: Copyright © 2024 Canh V. Pham (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.12252 (`arXiv:2405.12252v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Module Structure

The formalization models the Submodular Maximization under Knapsack (`SMK`) problem, the deterministic linear-query algorithm `\EDL` (Algorithm 1), its value-oracle query tree in `Cslib.FreeM (ValueQuery α ℝ)`, and the full Section 3 approximation and query-complexity analysis:

- `Papers/arxiv_2405_12252/Defs.lean`: `SMKInstance` (Definition 1), feasibility (`IsFeasible`), optimality (`IsOptimal`), maximum-cost elements (`IsMaxCostElem`), non-monotone submodular inequalities, and prefix-telescoping lemmas.
- `Papers/arxiv_2405_12252/Thresholds.lean`: Geometric density-threshold schedule (`epsPrime`, `edlLastIter`, `edlThreshold`), final-threshold upper bound (`edlThreshold_last_le`), window existence (`exists_edlThreshold_window`), and `O(\log(1/\epsilon)/\epsilon)` outer-loop pass bounds.
- `Papers/arxiv_2405_12252/LinearApprox.lean`: Self-contained deterministic single-pass `17`-approximation (`la17`, `la17WithBest`, `la17Query`, `≤ 5n` value queries) instantiating the Step 1 constant-factor preprocessor `\LA`.
- `Papers/arxiv_2405_12252/Algorithm.lean`: Literal (`edlLiteralPhase2`, `edlLiteral`) and repaired (`edlPhase2`, `edl`, `edlM`, `edlQuery`) implementations of Algorithm 1, the self-dual execution-trace invariant (`EDLTraceSpec`, `EDLTraceSpec.swap`), and exact value-oracle query bounds (`countQueries_edlQuery_le`, `countQueries_edlQuery_real_le`, `countQueries_edlQuery_real_le_half`, `edlQuery_upperBound`).
- `Papers/arxiv_2405_12252/SmallCostAnalysis.lean`: Trace-prefix helper lemmas and Lemma 1 (`lemma_r_small_of_trace`, `lemma_r_small`).
- `Papers/arxiv_2405_12252/Analysis.lean`: Lemma 2 (`lemma_r_large_one_side`, `lemma_r_large_of_trace`, `lemma_r_large_literal`, `lemma_r_large`, `lemma_r_large_case1_union`) and Theorem 1 (`theorem_edl_of_approx`, `edl_feasible`, `edl_approx`, `theorem_edl`, `theorem_edl_half`).
- `Papers/arxiv_2405_12252/Counterexamples.lean`: Public counterexamples to literal Algorithm 1 (`counterexample_literal_edl_phase2`, `counterexample_literal_edl`) and non-monotone weighted graph-cut joint non-vacuity witnesses (`nonvacuity_nonmonotone_r_small`, `nonvacuity_nonmonotone_r_large`).

## Paper-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2405_12252`) | Status |
| :--- | :--- | :--- |
| Definition 1 (`SMK`, `main.tex:190-198`) | `SMKInstance`, `IsFeasible`, `IsOptimal`, `IsMaxCostElem` | Formalized |
| Algorithm 1 literal (`\EDL`, `main.tex:214-256`) | `edlLiteralPhase2`, `edlLiteral` | Formalized (+ counterexample) |
| Algorithm 1 repaired (`\EDL^+`, `main.tex:214-256`) | `edl`, `edlM`, `edlQuery` | Formalized |
| Step 1 subroutine (`\LA`, `main.tex:216`) | `la17`, `la17WithBest`, `la17Query`, `la17_approx_nineteen` | Proved unconditionally |
| Lemma 1 (`lem:r-small`, `main.tex:273-275`) | `lemma_r_small_of_trace`, `lemma_r_small` | Proved (for repaired `\EDL^+`) |
| Lemma 2 (`lem:dla2`, `main.tex:432-446`) | `lemma_r_large_of_trace`, `lemma_r_large_literal`, `lemma_r_large`, `lemma_r_large_case1_union` | Proved (both literal and repaired) |
| Theorem 1 (`theo:dla`, `main.tex:510-513`) | `theorem_edl_of_approx`, `theorem_edl`, `theorem_edl_half`, `edlQuery_upperBound` | Proved (for repaired `\EDL^+`) |

## Upstream Libraries Reused

- `CslibFrontier.Algorithms.Lean.Submodular.Basic`: `IsSubmodular`, `marginalGain`, `modularSum`, `IsSubmodular.marginalGain_le`, `IsSubmodular.sub_le_sum_marginalGain_sdiff`, `IsSubmodular.add`.
- `CslibFrontier.Algorithms.Lean.Query.Submodular.ValueQuery`: `ValueQuery`, `ValueQuery.ask`, `ValueQuery.oracleOf`, `ValueQuery.eval_ask`.
- `Cslib.Algorithms.Lean.Query.FreeM` and `Cslib.Algorithms.Lean.Query.Bounds`: `Cslib.FreeM`, `FreeM.eval`, `FreeM.countQueries`, `Cslib.Query.UpperBound`.
- `CslibFrontier.Foundations.Data.List.EraseDups`: `List.nodup_eraseDups`, `List.toFinset_eraseDups`, `List.length_eraseDups`.

## Formalization Notes

1. **Final candidate selection in Algorithm 1 (`main.tex:251`, `arXiv:2405.12252`)**:
   The final selection step of Algorithm 1 (`main.tex:251`) selects `S = argmax_{T ∈ {X, Y}} f(T)` without comparing against the best singleton `{e*}` (or the Step 1 solution `S'`), whereas the proofs of Lemma 1 (`main.tex:363, 405`) and Theorem 1 (`main.tex:539`) use the inequality `f({r}) ≤ f(S)`. In `Counterexamples.lean`, `counterexample_literal_edl_phase2` and `counterexample_literal_edl` prove under standard Lean axioms that on a concrete 3-element monotone submodular knapsack instance with `B = 1`, unique optimal solution `O = {2}`, and `c(2) = 1 - (11/10)\epsilon' < (1 - \epsilon') B`, literal Algorithm 1 outputs `f(S) = (3/2)\epsilon' = (3/28)\epsilon` for every `\epsilon ∈ (0, 1)`, every valid `19`-approximation estimate `M ∈ [1/19, 1]`, and every ground-set ordering `xs`, violating `(5 + \epsilon) f(S) ≥ f(O)` (ratio `28 / (3\epsilon)`). Including the best singleton `{e*}`—already evaluated during Step 1 at zero additional query cost—in the final candidate set (`S = argmax_{T ∈ {X, Y, {e*}}} f(T)`, implemented by `edl` and `edlQuery`) resolves this discrepancy and yields unconditional proofs of Lemma 1 (`lemma_r_small`) and Theorem 1 (`theorem_edl`, `theorem_edl_half`).

2. **Lemma 2 clause (b) coefficient (`main.tex:436`, `arXiv:2405.12252`)**:
   In the statement of Lemma 2 (`lem:dla2`, `main.tex:436`), clause (b) reads `f(O ∪ X') ≤ 2 f(S) + \epsilon'(1 - \epsilon)\opt`, whereas the symmetric clause (e) (`main.tex:442`) and the Case 1 proof (`main.tex:460`) give `\epsilon'(1 - \epsilon')\opt`. Because Case 1 (`c(X) + c(r) ≤ B`) directly implies clause (c) (`f(O' ∪ X) ≤ 2 f(S) + \epsilon'\opt / 5`), the literal six-clause disjunction of Lemma 2 holds unconditionally for both literal Algorithm 1 (`lemma_r_large_literal`) and repaired Algorithm 1 (`lemma_r_large`), while `lemma_r_large_case1_union` separately records the Case 1 union bound with `\epsilon'(1 - \epsilon')\opt`.

3. **Unconditional instantiation of Step 1 (`\LA`, `main.tex:216`)**:
   Algorithm 1 invokes a linear-query deterministic `19`-approximation subroutine `\LA` (Pham et al., IJCAI 2023) to compute `M = f(S') ∈ [\opt / 19, \opt]`. To avoid external axioms, `LinearApprox.lean` proves a self-contained deterministic single-pass `17`-approximation `la17` / `la17Query` (`la17_approx`, `la17_approx_nineteen`) using at most `5n` value queries. All core analysis theorems are also stated in trace-parameterized form (`lemma_r_small_of_trace`, `lemma_r_large_of_trace`, `theorem_edl_of_approx`) valid for any `19`-approximation Step 1 subroutine.

4. **Explicit query-complexity bounds (`main.tex:511`)**:
   Because `\log(1/\epsilon) → 0` as `\epsilon → 1⁻`, `theorem_edl` proves the exact bound `(2 * edlLastIter ε + 7) * n ≤ 300 n (1 + \log(1/\epsilon)) / \epsilon` for all `\epsilon ∈ (0, 1)`, while `theorem_edl_half` proves the pure logarithmic form `≤ 650 n \log(1/\epsilon) / \epsilon` for all `\epsilon ∈ (0, 1/2]`. Uniform linearity in `n` is additionally packaged as `edlQuery_upperBound` (`Cslib.Query.UpperBound`).

5. **Proof-step refinements preserving all theorem statements**:
   Three local proof steps in Section 3 are strengthened in the formal proofs without altering any theorem statement: in Lemma 1 Case 1 (`main.tex:300`), `O' \ Y^q` is partitioned according to membership in `X^{< y_{u+1}}` so submodularity and rejection bounds apply on feasible prefixes; in Lemma 1 Case 2 (`main.tex:403`), the marginal-gain sums over `O ∩ X` and `X^{t+1} \ O'` are kept disjoint by casing on `r ∈ X^{t+1}` to account for `f(X^{t+1})`; and in Theorem 1 (`main.tex:524`), the omitted combination of clauses `(c)` and `(f)` is proved directly using `f(O) ≤ f(O' ∪ X') + f(O' ∪ Y') + f({r})`.

6. **Non-monotone non-vacuity verification**:
   `Counterexamples.lean` constructs explicit strictly non-monotone (`¬ Monotone f`) weighted graph-cut `SMKInstance`s on `Fin 4` with `|O| = 2` inhabiting both the small-cost regime (`nonvacuity_nonmonotone_r_small`) and the large-cost regime with `O \ {r} ≠ ∅` (`nonvacuity_nonmonotone_r_large`).
