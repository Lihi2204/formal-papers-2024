# Simple $k$-crashing Plan with a Good Approximation Ratio (`arXiv:2404.10514`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Simple $k$-crashing Plan with a Good Approximation Ratio*
- **Author(s)**: Ruixi Luo, Kai Jin, Zelin Ye
- **Copyright**: Copyright © 2024 Ruixi Luo, Kai Jin, Zelin Ye
- **Source**: https://arxiv.org/abs/2404.10514 (`arXiv:2404.10514v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, propositions, theorems, algorithms, and counterexamples in Ruixi Luo, Kai Jin, and Zelin Ye, *Simple $k$-crashing Plan with a Good Approximation Ratio* (`arXiv:2404.10514`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 2 — Greedy $k$-crashing in AOE Project Networks**:
   - Models activity-on-edge (AOE) acyclic project networks with normal/minimum activity durations, linear crashing costs, and convex (monotone marginal) crashing costs.
   - Proves Proposition 1, Proposition 2, Proposition 3, Proposition 4, Lemma 2 (monotonicity of optimal 1-crashing cuts along a $k$-crashing decomposition), Lemma 1 (`k`-scaling lower bound on any $k$-crashing plan), existence and correctness of Algorithm 1 (greedy 1-crashing), and **Theorem 1**: the greedy $k$-crashing plan achieves the harmonic approximation ratio $H_k = \sum_{i=1}^k \frac{1}{i}$ for both linear and convex crashing costs.
   - Formalizes the Section 2.3 5-job counterexample (`k = 2`) where greedy costs `28` versus optimal cost `20`.

2. **Section 3 — Greedy $k$-LIS Problem**:
   - Models strictly increasing subsequences (verified against `List.Sublist`), $k$-LIS solutions, and Algorithm 2 (iteratively extracting a longest remaining increasing subsequence).
   - Proves Lemma 3, the $k = 2$ warm-up `3 / 4`-approximation, the inductive lower bound Equation `(eqn:kG)`, and **Theorem 2**: greedy $k$-LIS achieves approximation ratio $1 - \bigl(\frac{k-1}{k}\bigr)^k > 1 - \frac{1}{e}$.
   - Formalizes the Section 3 length-10 counterexample for $k = 2$ (`9 < 10`) and Section 3.2's $k \times k$ anti-diagonal matrix family (**Lemma 4** and Equation `(equa:3/4)`), proving that greedy can achieve $\frac{g_k}{|\mathrm{OPT}|} = \frac{1}{k^2} \lceil \frac{3}{4} k^2 \rceil$ for every $k \ge 1$ (exact ratio `3 / 4` for all even $k \ge 2$).

## Module Structure

All declarations live in `namespace Papers.arxiv_2404_10514` and are re-exported by `Papers.arxiv_2404_10514` (`Papers/arxiv_2404_10514.lean`):

- `Papers/arxiv_2404_10514/Crashing/Defs.lean`: `AOENetwork`, `Project`, `ConvexProject`, paths, durations, critical subgraphs, $s$-$t$ cuts, inclusion-minimal minimum cuts, and greedy crashing plans.
- `Papers/arxiv_2404_10514/Crashing/Cuts.lean`: Proposition 1 and characterization of optimal 1-crashing plans via minimum cuts of the critical subgraph.
- `Papers/arxiv_2404_10514/Crashing/Decomposition.lean`: Propositions 2, 3, and 4, Lemma 2, and `CrashingDecomposition`.
- `Papers/arxiv_2404_10514/Crashing/Approximation.lean`: Lemma 1, Algorithm 1 existence/correctness, Theorem 1 (linear and convex costs), and the Section 2.3 counterexample.
- `Papers/arxiv_2404_10514/KLIS/Defs.lean`: `subseqList`, `IsIncreasingSubseq`, `IsKLISSolution`, `IsOptimalKLIS`, `IsGreedyKLIS`, and existence of optimal and greedy $k$-LIS solutions.
- `Papers/arxiv_2404_10514/KLIS/Approximation.lean`: Lemma 3, $k = 2$ equations, Equation `(eqn:kG)`, Theorem 2, and the Section 3 small counterexample.
- `Papers/arxiv_2404_10514/KLIS/LowerBound.lean`: Section 3.2 $k \times k$ matrix sequence `lowerBoundSeq`, `lowerBoundSeq_three`, `lowerBoundOpt`, `diagSubseq`, `lowerBoundGreedy`, Lemma 4, and Equation `(equa:3/4)`.

## Source-to-Lean Result Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2404_10514` |
| :--- | :--- |
| Section 2.1 model & AOE networks (`main.tex:152-243`) | `AOENetwork`, `Project`, `ConvexProject`, `AOENetwork.duration`, `AOENetwork.criticalGraph`, `AOENetwork.IsCrashingPlan`, `AOENetwork.kMax` |
| Algorithm 1 (`alg:greedy-crashing`, `main.tex:245-260`) | `Project.IsGreedyCrashingPlan`, `Project.exists_isGreedyCrashingPlan`, `Project.isExactCrashingPlan_of_greedy`, `ConvexProject.exists_isGreedyCrashingPlan`, `ConvexProject.isExactCrashingPlan_of_greedy` |
| Theorem 1 (`thm:upper bound`, `main.tex:262-297, 651-657`) | `Project.greedy_planCost_le_harmonic_mul`, `Project.greedy_planCost_le_mathlib_harmonic_mul`, `Project.greedy_planCost_le_harmonic_mul_of_pos_cost`, `ConvexProject.greedy_planCost_le_harmonic_mul` |
| Lemma 1 (`lemma:k-cost`, `main.tex:269-271, 424-437`) | `Project.mul_optOneCost_le_of_isCrashing`, `ConvexProject.mul_optOneCost_le_of_isCrashing` |
| Proposition 1 (`prop:cut-and-plan`, `main.tex:307-360`) | `AOENetwork.exists_cut_subset_support_of_isCrashing`, `Project.isOptimalOneCrashingPlan_of_isMinCut`, `ConvexProject.isOptimalOneCrashingPlan_of_isMinCut` |
| Proposition 2 (`prop:sub-project-duration`, `main.tex:397-413, 456-480`) | `AOENetwork.subDuration_critEdges_step`, `AOENetwork.exists_cut_next_step`, `AOENetwork.exists_crashingDecomposition` |
| Proposition 3 (`prop:N_i*-subset`, `main.tex:414-419, 482-537`) | `AOENetwork.disjoint_critEdges_revCutEdges`, `AOENetwork.cut_subset_critEdges_step`, `CrashingDecomposition.two_formulas` |
| Lemma 2 (`lemma:monotone`, `main.tex:420-423, 539-648`) | `AOENetwork.cutCost_step_le`, `CrashingDecomposition.cutCost_le_of_le` |
| Proposition 4 (`prop:cut-of-N_i*`, `main.tex:558-634`) | `AOENetwork.exists_cut_subset_upper`, `AOENetwork.exists_cut_subset_lower` |
| Section 2.3 counterexample (`subsect:counter-example`, `main.tex:659-679`) | `counterexampleProject`, `counterexample_duration`, `counterexample_isGreedy`, `counterexample_greedy_cost`, `counterexample_isOpt`, `counterexample_opt_cost`, `counterexample_greedy_suboptimal` |
| Section 3 $k$-LIS & Algorithm 2 (`sec:k-LIS`, `main.tex:681-715`) | `KLIS.IsIncreasingSubseq`, `KLIS.IsKLISSolution`, `KLIS.IsOptimalKLIS`, `KLIS.IsGreedyKLIS`, `KLIS.exists_isOptimalKLIS`, `KLIS.exists_isGreedyKLIS` |
| Section 3 small counterexample (`main.tex:137, 698-699`) | `KLIS.klisCounterexampleSeq`, `KLIS.klisCounterexample_isOpt`, `KLIS.klisCounterexample_isGreedy`, `KLIS.klisCounterexample_suboptimal` |
| $k = 2$ warm-up (`eqn:bound_r`–`eqn:relation_A_L-2`, `main.tex:716-757`) | `KLIS.k2_bound_r`, `KLIS.k2_relation_A_L_1`, `KLIS.k2_relation_A_L_2`, `KLIS.k2_approx_three_fourths` |
| Lemma 3 (`lemma:Lower`, `main.tex:765-793`) | `KLIS.sum_card_remSubseq_ge`, `KLIS.mul_greedy_add_prefix_ge` |
| Theorem 2 (`eqn:ratio`, `main.tex:795-832`) | `KLIS.mul_greedyPrefixLen_ge_geom_sum`, `KLIS.one_sub_exp_inv_lt_one_sub_pow`, `KLIS.greedy_totalLen_ge_mul`, `KLIS.greedy_approx_ratio` |
| Section 3.2 construction & `k = 3` example (`main.tex:834-877`) | `KLIS.lowerBoundSeq`, `KLIS.lowerBoundSeq_three`, `KLIS.lowerBoundOpt_isOptimal`, `KLIS.diagSubseq`, `KLIS.card_diagSubseq` |
| Lemma 4 & Equation `equa:3/4` (`main.tex:838, 879-921`) | `KLIS.lowerBoundGreedy_isGreedy`, `KLIS.totalLen_lowerBoundGreedy`, `KLIS.totalLen_lowerBoundGreedy_of_even`, `KLIS.totalLen_lowerBoundGreedy_of_odd`, `KLIS.totalLen_lowerBoundGreedy_eq_ceil`, `KLIS.lowerBound_approx_ratio`, `KLIS.lowerBound_approx_ratio_of_even` |

## Modeling Conventions

- **Zero-cost crashing slopes (`c_e = 0`)**: The formalization permits arbitrary nonnegative slopes `c : E → ℝ≥0` (and arbitrary monotone marginal costs `margCost : E → ℕ → ℝ≥0` in `ConvexProject`), using inclusion-minimal minimum cuts (`AOENetwork.IsMinCut`) and exact 1-crashing optimal plans (`IsOptimalOneCrashingPlan`), matching `main.tex:258, 304-305`. For strictly positive slopes (`∀ e, 0 < N.cost e`), `AOENetwork.isMinCut_of_pos_cost`, `Project.isOptimalOneCrashingPlan_of_pos_cost`, and `Project.greedy_planCost_le_harmonic_mul_of_pos_cost` prove that cost-minimality automatically implies inclusion-minimality and exactness.
- **Strictly increasing subsequences in $k$-LIS**: Following Section 3.2 (`main.tex:856, 887, 905-909`), `KLIS.IsIncreasingSubseq` models strictly increasing subsequences (`p < q → ω p < ω q`), with `KLIS.subseqList_sublist` and `KLIS.subseqList_pairwise_lt_iff` certifying exact correspondence with `List.Sublist` and `List.Pairwise (· < ·)`.
- **Division-free and guarded ratio forms**: Theorem 2 is proved both unconditionally in division-free form (`KLIS.greedy_totalLen_ge_mul`) and in ratio form (`KLIS.greedy_approx_ratio`) under the nonemptiness guard `0 < totalLen L`.

## Upstream Libraries Used

- **TauCeti**: `TauCeti.ArrowWalk` (`TauCeti.Combinatorics.Network.Walk`), `TauCeti.Quiver.IsAcyclic` (`TauCeti.RepresentationTheory.Quiver.Acyclic.Basic`), `TauCeti.TerminalCut.IsAdmissible` (`TauCeti.Combinatorics.Network.MinimumCut.Basic`).
- **Mathlib**: `Quiver.Path.addWeight` (`Mathlib.Combinatorics.Quiver.Path.Weight`), `harmonic` and `harmonic_eq_sum_Icc` (`Mathlib.NumberTheory.Harmonic.{Defs,Bounds}`), `Real.one_sub_lt_exp_neg` (`Mathlib.Analysis.Complex.Exponential`), `List.sublist_of_subperm_of_pairwise` (`Mathlib.Data.List.Sort`), `Nat.ceil` (`Mathlib.Algebra.Order.Floor.Defs`, `Mathlib.Algebra.Order.Archimedean.Real.Basic`), and standard `Finset` / `NNReal` / `Real` APIs.
