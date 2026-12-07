# Learning Closed Signal Flow Graphs (`arXiv:2407.00245`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Learning Closed Signal Flow Graphs*
- **Author(s)**: Ekaterina Piotrovskaya, Leo Lobski, Fabio Zanasi
- **Copyright**: Copyright © 2024 Ekaterina Piotrovskaya, Leo Lobski, Fabio Zanasi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.00245 (`arXiv:2407.00245v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes *Learning Closed Signal Flow Graphs* (`arXiv:2407.00245`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It covers all definitions, preliminary characterizations (rational streams, closed signal flow graphs, weighted stream automata), the cSFG learning algorithm (Algorithm 1), its correctness proof, its query and arithmetic complexity bounds, the exponential-doubling refinement (Remark `compimrp`), and the worked examples from the paper.

## Module Structure

- [Papers/arxiv_2407_00245.lean](Papers/arxiv_2407_00245/): root export module.
- [Papers/arxiv_2407_00245/RationalStreams.lean](Papers/arxiv_2407_00245/RationalStreams.lean): stream derivatives, polynomial and rational streams via `PowerSeries` and `LinearRecurrence`, derivative-subspace dimension `rationalOrder`, and the linear-independence lemma.
- [Papers/arxiv_2407_00245/WeightedAutomata.lean](Papers/arxiv_2407_00245/WeightedAutomata.lean): `WFA`, `WSA`, path-weight semantics, matrix-power formula, Cayley–Hamilton rationality & state-count lower bound, companion WSA construction, and the rational-stream / WSA equivalence.
- [Papers/arxiv_2407_00245/SignalFlowGraphs.lean](Papers/arxiv_2407_00245/SignalFlowGraphs.lean): finite directed multigraph `SignalFlowGraph` and `ClosedSFG` carriers with exact generator degree and cycle-through-register invariants, well-founded operational/equational semantics, uniqueness of semantics, and reduction to linear recurrences bounded by register count.
- [Papers/arxiv_2407_00245/CompanionCSFG.lean](Papers/arxiv_2407_00245/CompanionCSFG.lean): explicit `i`-register hypothesis cSFG construction, register stream equations, exact duality with `companionWSA`, the rational-stream / cSFG equivalence, and the Fibonacci and `a + n + 1` examples.
- [Papers/arxiv_2407_00245/LearningAlgorithm.lean](Papers/arxiv_2407_00245/LearningAlgorithm.lean): `ObservationTable`, `rowFn`, `lastRowFn`, `IsClosed`, `coeffFn`, register linear system `IsRegInitSol`, Algorithm 1 (`learnCSFG`), correctness, Section 4 complexity bounds, Remark `compimrp` exponential doubling (`learnCSFGExp`), and concrete witnesses over `ℚ`.

## Statement Correspondence

All declarations live in `namespace Papers.arxiv_2407_00245`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Stream derivative, polynomial & rational streams (`main.tex:76-78`) | `streamDeriv`, `iterDeriv`, `IsPolynomialStream`, `IsRationalStream`, `isRationalStream_alternating` |
| Lemma (`\label{Linear independence}`, `main.tex:79-82`) | `rationalOrder_spec`, `rational_stream_linear_independence`, `zero_stream_rational_no_pos_linIndep`, `zero_stream_no_pos_prefix_linIndep` |
| Signal flow graphs & Definition (`\label{cSFGs}`, `main.tex:90-100`) | `SFGLabel`, `SignalFlowGraph`, `ClosedSFG`, `ClosedSFG.IsSemantics`, `ClosedSFG.evalVertex`, `ClosedSFG.stream`, `ClosedSFG.evalVertex_unique` |
| Example cSFGs: Fibonacci (`main.tex:53-57`) & `a + n + 1` (`main.tex:101-102`) | `fibStream`, `fibonacciCSFG`, `fibonacciCSFG_stream`, `linearStreamCSFG`, `linearStreamCSFG_stream` |
| Theorem (`\label{Stream to SFG}`, `main.tex:104-106`) | `isRationalStream_iff_exists_csfg`, `ClosedSFG.isRationalStream_of_csfg` |
| WFA, WSA, path semantics & example (`main.tex:109-129`) | `WFA`, `WSA`, `wsaEquivWFAUnit`, `WSA.pathCost`, `WSA.stream`, `WSA.stream_eq_sum_paths`, `WSA.stream_eq_pow_mulVec`, `linearStreamWSA`, `linearStreamWSA_stream_zero` |
| Theorem (`\label{Linear System to WSA}`, `main.tex:130-133`) | `isRationalStream_iff_exists_wsa`, `isRationalStream_of_wsa`, `exists_wsa_of_isRationalStream` |
| Observation table, `row`, `srow`, closedness & `cs` (`main.tex:137-152`) | `ObservationTable`, `prefixTable`, `rowFn`, `lastRowFn`, `ObservationTable.IsClosed`, `coeffFn` |
| Hypothesis cSFG & companion WSA (`main.tex:158-194`) | `companionWSA`, `companionRegStream`, `hypothesisCSFG`, `hypothesisCSFG_stream`, `hypothesisCSFG_stream_eq_wsa`, `hypothesisCSFG_stream_canonical` |
| Algorithm 1 (`\label{alg:cap}`, `main.tex:197-221`) | `CoeffSolver`, `RegInitSolver`, `LearnOutput`, `learnCSFG` |
| Theorem (`\label{thm:correctness}`, `main.tex:228-259`) | `algorithm_correctness`, `hypothesis_computes_stream_of_ge_order`, `isRegInitSol_canonical`, `isRegInitSol_unique_at_order` |
| Section 4 termination & complexity (`main.tex:261-272`) | `learnCSFG_complexity_bounds`, `zero_stream_table_size_gt_order` |
| Remark (`\label{compimrp}`, `main.tex:274-276`) | `learnCSFGExp`, `algorithmExp_correctness`, `learnCSFGExp_complexity_bounds` |
| Non-degenerate witnesses (`ℚ`) | `fibonacci_learning_witness`, `delayedImpulse_learning_witness` |

## Formalization Notes

1. **Nonzero stream hypothesis for Lemma (`\label{Linear independence}`, `main.tex:79-82`, `arXiv:2407.00245`) and Section 4 table-size bound (`main.tex:264`)**:
   - The zero stream `σ = 0` is rational (`0 / 1`, proved in `isRationalStream_zero`), yet it has no `n ≥ 1` for which `{σ⁽⁰⁾, ..., σ⁽ⁿ⁻¹⁾}` is linearly independent (either in `k^ω` or as length-`n` prefix vectors in `k^n`). This boundary case is verified under standard Lean axioms by `zero_stream_rational_no_pos_linIndep` and `zero_stream_no_pos_prefix_linIndep`.
   - With the hypothesis `σ ≠ 0`, `rational_stream_linear_independence` proves the full statement with a unique `n ≥ 1` (equal to `rationalOrder σ`), establishing linear independence both in `ℕ → k` and in `Fin n → k`, together with unique recurrence coefficients.
   - Correspondingly, for `σ = 0` the derivative subspace has dimension `rationalOrder 0 = 0`, whereas Algorithm 1 initializes `S = E = {0}` and terminates at `|S| = |E| = 1` (`zero_stream_table_size_gt_order`). Correctness (`algorithm_correctness`) holds unconditionally for all rational streams including `σ = 0`, and all Section 4 bounds (`|S| = |E| = n`, `csCalls = n`, `eqQueries ≤ n`, `maxMemIdx = 2n - 1`, `gaussWork ≤ n⁴`) hold for every nonzero rational stream (`learnCSFG_complexity_bounds`).
2. **Graph and pseudocode indexing conventions**:
   - In the `i`-register hypothesis cSFG construction (`main.tex:158-168`), for `i ≥ 2` the feedback multiplier `n_j` (`j ∈ {1, ..., i - 1}`) connects to adder `a_{j - 1}` (which feeds register `r_j`), matching the register stream equations in `main.tex:249-254`. For `i = 1`, the single output multiplier `m_0` connects directly to the output vertex `o` (omitting a 1-input final adder) so that every `+`-labelled vertex strictly satisfies the `≥ 2` in-degree requirement of `main.tex:90`.
   - In Algorithm 1 (`main.tex:207-211`), the unit forward transitions `t(s)(s + 1) = 1` are restricted to `s < i - 1`, matching the companion WSA diagram in `main.tex:175-192` and the proof in `main.tex:235-244`.
