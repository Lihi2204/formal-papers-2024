# Formalization of *A Simple and Fast Algorithm for Fair Cuts* (`arXiv:2411.19098`)

## Source & Attribution

- **Title**: *A Simple and Fast Algorithm for Fair Cuts*
- **Author(s)**: Jason Li, Owen Li
- **Copyright**: Copyright © 2024 Jason Li, Owen Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19098 (`arXiv:2411.19098`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, and theorems from *A Simple and Fast Algorithm for Fair Cuts* (`arXiv:2411.19098`, `main.tex`) in Lean 4 (`v4.36.0`) under `namespace Papers.arxiv_2411_19098`.

Every mathematical result in the paper—including Sherman's duality dichotomy (Theorem 8), the subgraph/residual operator-norm bound (Lemma 9), the continuous and discrete threshold-cut analysis and incremental prefix sweep (Lemma 10), approximate residual-graph `(s, t)`-max-flow/min-cut (Theorem 4), the flow-step and cut-step progress lemmas (Lemmas 5 and 6), the fairness guarantee (Lemma 7), the randomized `PMF` union bound, and both main fair-cut theorems (Theorems 3 and 1)—is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Upstream Reuse

The formalization directly builds on existing upstream declarations from `Mathlib` and `CslibFrontier`:

- `Cslib.WeightedCut.IsMultigraph`, `Cslib.WeightedCut.cutWeight`, `Cslib.WeightedCut.IsNonTrivialCut` (`CslibFrontier.Foundations.Combinatorics.WeightedCut`) for integral-capacity undirected multigraphs and cut capacities.
- `Cslib.Algorithms.Lean.Submodular.IsSubmodular` (`CslibFrontier.Algorithms.Lean.Submodular.Basic`) for submodularity of the directed cut function.
- `Matrix.not_exists_mulVec_le_iff` (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`) for the unconditional proof of Theorem 8 (`sherman_cor_1_8`).
- `Cslib.Probability.PMF.toOuterMeasure_bind_failure_le` (`CslibFrontier.Probability.PMF.EventBind`) and `PMF` (`Mathlib.Probability.ProbabilityMassFunction.Monad`) for the `L`-step randomized high-probability union bound (`fairCutRunPMF_failure_le`, `fairCutRunPMF_whp`).
- `Mathlib.Analysis.Matrix.Normed` and `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic` for matrix/vector norms and the continuous threshold-cut integral identities.

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2411_19098.lean` | Thin root umbrella re-exporting all five submodules. |
| `Papers/arxiv_2411_19098/Defs.lean` | `DirGraph`, `UndirGraph`, `UndirGraph.ofNat`, `DirGraph.cutCap`, `DirGraph.isSubmodular_cutCap`, flows, `cancelAntiParallel`, `residualGraph`, `augmentUndirFlow`, Definition 2 (`IsFairCut`, `isFairCut_iff_netFlow`), `linftyOpNorm`, `IsRightStochastic`, `nnz`, `colSparsity`, `divergenceMatrix`, `capDiag`, `optCongestion`, and `IsCongestionApproximator`. |
| `Papers/arxiv_2411_19098/OperatorNorm.lean` | Induced `∞ → ∞` norm characterization (`linftyOpNorm_le_iff_forall_mulVec`), Lemma 9 (`operator_norm_subgraph_le_two`), residual-graph norm bound (`operator_norm_residual_le_four`), and matrix sparsity bounds (`nnz_mul_divergence_capDiag_le`, `nnz_stackNeg_le`). |
| `Papers/arxiv_2411_19098/ThresholdCut.lean` | `potentialFlow`, `thresholdSet`, `demandSum`, continuous integral identities (`integral_demandSum_thresholdSet`, `integral_cutCap_thresholdSet`), discrete sorted-prefix telescoping, Lemma 10 (`threshold_cut_prefix_exists`), explicit incremental sweep algorithm (`findThresholdCut`, `findThresholdCut_spec`, `findThresholdCut_st_cut`), and `2 m` sweep edge work (`sum_outDeg_add_inDeg_eq_two_mul_arcCount`). |
| `Papers/arxiv_2411_19098/ResidualMaxFlow.lean` | Theorem 8 (`sherman_cor_1_8`), general-demand max-flow/min-cut (`exists_feasibleFlow_of_forall_cutCap`), unconditional `1`-congestion approximator (`exactCutMatrix`, `isCongestionApproximator_exactCutMatrix`), Theorem 4 (`s_t_cut_flow_via_approximator`, `s_t_cut_flow`, `residualFlowCutSolver`), and stacked-matrix sparsity bound (`s_t_cut_flow_nnz_bound`). |
| `Papers/arxiv_2411_19098/FairCutAlgorithm.lean` | Per-iteration filtering (`filteredGraph`, `stepResidual`, `progressMeasure`), Lemmas 5–7 (`progress_flow`, `progress_cut`, `fair_cut_output_correct`), explicit loop (`fairCutRun`), randomized `PMF` union bound (`fairCutRunPMF_failure_le`, `fairCutRunPMF_whp`), Theorem 3 (`main_convenient`), Theorem 1 (`main_fair_cut`, `mainIterCount_le_log_bound`), and 4-vertex diamond positive/negative sharpness witnesses. |

## Source-to-Lean Correspondence

All ten compiled definitions, lemmas, and theorems from the source paper (`main.tex`) are formalized:

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2411_19098.*`) | Module |
| --- | --- | --- | --- |
| Theorem 1 (`thm:main`) | `main.tex:86-88` | `main_fair_cut`, `mainIterCount_le_log_bound`, `fairCutRunPMF_whp` | `FairCutAlgorithm.lean` |
| Definition 2 (`α`-fair cut) | `main.tex:107-112` | `IsFairCut`, `isFairCut_iff_netFlow`, `IsFairCut.cutCap_le_mul_cutCap` | `Defs.lean` |
| Theorem 3 (`thm:main-convenient`) | `main.tex:144-146` | `main_convenient`, `convenientIterCount` | `FairCutAlgorithm.lean` |
| Theorem 4 (`thm:s-t-cut-flow`) | `main.tex:149-155, 337-390` | `s_t_cut_flow_via_approximator`, `s_t_cut_flow`, `s_t_cut_flow_nnz_bound` | `ResidualMaxFlow.lean` |
| Lemma 5 (`lem:progress-flow`) | `main.tex:185-195` | `progress_flow` | `FairCutAlgorithm.lean` |
| Lemma 6 (`lem:progress-cut`) | `main.tex:197-209` | `progress_cut` | `FairCutAlgorithm.lean` |
| Lemma 7 (fairness of output) | `main.tex:212-223` | `fair_cut_output_correct` | `FairCutAlgorithm.lean` |
| Theorem 8 (`thm:Sherman-1.8`) | `main.tex:237-243` | `sherman_cor_1_8` | `ResidualMaxFlow.lean` |
| Lemma 9 (`lem:operator-norm`) | `main.tex:262-282` | `operator_norm_subgraph_le_two`, `operator_norm_residual_le_four` | `OperatorNorm.lean` |
| Lemma 10 (`lem:threshold-cut`) | `main.tex:286-335` | `threshold_cut_prefix_exists`, `findThresholdCut_spec`, `findThresholdCut_st_cut`, `sum_outDeg_add_inDeg_eq_two_mul_arcCount` | `ThresholdCut.lean` |

## Scope and Modeling Choices

- **Computational-model scope**: Every mathematical correctness, duality, approximation, sparsity, iteration-count, and `PMF` union-bound claim is proved unconditionally under standard Lean axioms. Specifically, we prove `L = O(log n)` iterations for polynomial capacities and `ε ≥ 1 / poly(n)` (`convenientIterCount`, `mainIterCount_le_log_bound`), `nnz(A_2) ≤ 4 · colSparsity(R) · m` (`s_t_cut_flow_nnz_bound`), `2 m` total incremental arc inspections in the threshold-cut sweep (`sum_outDeg_add_inDeg_eq_two_mul_arcCount`), and the `L`-step randomized union bound (`fairCutRunPMF_whp`). A machine-level Word-RAM runtime realization of the two externally cited Sherman (STOC 2017) subroutines (Corollary 1.8 and Theorem 4.4) is outside scope; their mathematical existential/duality content is proved unconditionally (`sherman_cor_1_8`, `isCongestionApproximator_exactCutMatrix`, `s_t_cut_flow_via_approximator`).
- **Anti-parallel-free flows in Definition 2 and flow augmentation**: Undirected flows in `IsFairCut` (`Defs.lean`) are modeled as anti-parallel-free feasible flows (`IsFeasibleSimpleFlow`), proved equivalent (`isFairCut_iff_netFlow`) to feasible flows whose net forward flow `f(u, v) - f(v, u)` is at least `(1 / α) c_G(u, v)` on every arc `(u, v) ∈ ∂⃗ S`. This rules out degenerate zero-value bidirectional circulations (`f(u, v) = f(v, u) = c_G(u, v)`), and is verified non-degenerate by the negative sharpness witness `diamond_not_isFairCut_three_halves`.
- **Rescaling in Lemma 7**: Adding the `L` congestion-`ε` error flows `r_1, ..., r_L` to `f_{L+1}` yields an `(s, t)`-flow of congestion at most `1 + Lε`; dividing by `1 + Lε` restores feasibility (`congestion ≤ 1`) and yields exact fairness parameter `1 + (4L + 8)ε` whenever `(L + 4)ε ≤ 1 / 2`.
- **Disconnected subgraphs**: Removing saturated cut edges in `filteredGraph` can disconnect `G_i`; `IsCongestionApproximator` is therefore quantified over routable demands `IsRoutableDemand G d` with `optCongestion : ℝ≥0∞`, and `s_t_cut_flow_via_approximator` handles zero-capacity `(s, t)`-cuts directly before invoking the congestion approximator.
