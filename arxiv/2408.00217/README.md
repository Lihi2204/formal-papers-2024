# Load Balancing in Federated Learning (`arXiv:2408.00217v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, return-time analysis, and variance-minimization theorems in Alireza Javani and Zhiying Wang, *Load Balancing in Federated Learning* (`arXiv:2408.00217v1`).

## Source & Attribution

- **Title**: *Load Balancing in Federated Learning*
- **Author(s)**: Alireza Javani, Zhiying Wang
- **Copyright**: Copyright © 2024 Alireza Javani, Zhiying Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.00217 (`arXiv:2408.00217v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, moment derivations, optimization theorems, and remarks in Sections II–III (`\label{sec:problem}` and `\label{sec:selection}`) of `arXiv:2408.00217v1`, together with exact analytical evaluations for the parameter regimes in Section IV (`\label{sec:simulation}`, `n = 100, k = 15, m = 10`). Empirical deep-learning training curves on MNIST, CIFAR-10, and CIFAR-100 (Figures 1–3) are outside the formal scope.

## Module Structure

| Source Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section II, Eqs. (1)–(3) | `Papers/arxiv_2408_00217/ProblemSetting.lean` | `fedAvgEqualWeight_eq_inv`, `ageEvolution`, `ageEvolutionNat`, `ageEvolution_add_one_of_first_return` |
| Section III.A (Random Selection), Eqs. (4)–(6) | `Papers/arxiv_2408_00217/ProblemSetting.lean` | `randomSelectionShiftedLaw`, `randomSelection_pmf`, `randomSelection_mean`, `randomSelection_variance` |
| Section III.B (Markov Chain & Moments), Fig. 1, Eqs. (7)–(17) | `Papers/arxiv_2408_00217/MarkovChainModel.lean` | `ageTransitionMatrix`, `ageTransitionKernel`, `isUnichain_ageTransitionMatrix`, `steadyStateDist`, `kac_steadyStateDist_zero`, `expectedReturnFrom`, `secondMomentFrom`, `returnTimeVariance` |
| Section III.B (Path-Space Return-Time Law) | `Papers/arxiv_2408_00217/ReturnTimeLaw.lean` | `ageReturnTime`, `returnTimePMF`, `markovChainLaw_ageReturnTime_eq_succ`, `ae_ageReturnTime_ne_top`, `integral_returnTime_eq_expectedReturnFrom_zero`, `variance_returnTime_eq_returnTimeVariance` |
| Section III.B (Theorems 1–2 & Remarks 1–2) | `Papers/arxiv_2408_00217/VarianceOptimization.lean` | `returnTimeVariance_one`, `optimalPolicyM1`, `optimal_m1_case_le_half`, `optimal_m1_case_ge_half`, `optimal_m1_lt_randomSelection`, `optimalPolicyGeneral`, `optimal_general_case_le`, `optimal_general_case_ge`, `optimalVariance_antitone_in_m`, `optimalVariance_saturates`, `optimalVariance_lt_randomSelection` |
| Section IV (`\label{sec:simulation}`, Parameter Benchmarks) | `Papers/arxiv_2408_00217/Examples.lean` | `simBenchmark_feasible`, `simBenchmark_isUnichain`, `simBenchmark_optimal_probs`, `simBenchmark_optimal_variance`, `simBenchmark_pathSpace_variance`, `nonsaturatedBenchmark_optimal_variance`, `m1LowRateBenchmark_variance`, `m1HighRateBenchmark_variance` |
