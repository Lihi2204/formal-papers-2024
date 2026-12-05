# Probabilistic Analysis on General Probabilistic Scheduling Problems

This directory contains a complete Lean 4 formalization of Daiki Suruga, *"A probabilistic analysis on general probabilistic scheduling problems"* (`arXiv:2401.15677v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three technical clarifications identified while formalizing the compiled LaTeX source of Daiki Suruga, *"A probabilistic analysis on general probabilistic scheduling problems"* (`arXiv:2401.15677v1`), together with their Lean 4 witnesses and formal statements.

### 1. Non-Optimality of the Total-Work Threshold Discard Set at Finite $n$

- **Source location**: `arXiv:2401.15677v1`, Section 6 (`Second-order_asymptotics.tex`, lines 24–28, inside the proof of Theorem 2).
- **Statement in source**: Defining $R_n^+(\varepsilon) := \inf\{\alpha \ge 0 \mid \Pr(\frac{1}{n v_{\mathrm{sum}}} T_n(J^n) > \alpha) \le \varepsilon\}$ and $S_n^{\mathrm{opt}} := \{j^n \mid \frac{1}{n v_{\mathrm{sum}}} T_n(j^n) > R_n^+(\varepsilon)\}$, the proof asserts that for every scheduling $(\phi_n, S_n)$ with $\Pr(S_n) \le \varepsilon$,
  $$\mathrm{COST}(\phi_n^{\mathrm{opt}}, S_n^{\mathrm{opt}}) \le \mathrm{COST}(\phi_n, S_n),$$
  so $(\phi_n^{\mathrm{opt}}, S_n^{\mathrm{opt}})$ achieves the exact minimum error-constrained cost.
- **Note**: While $\phi_n^{\mathrm{opt}}$ minimizes $\mathrm{SPAN}(\phi_n, j^n)$ pointwise for each $j^n$, the optimal makespan $\mathrm{SPAN}(\phi_n^{\mathrm{opt}}, j^n)$ is not a monotone function of the total unit-speed processing time $T_n(j^n)$ when $m \ge 2$. Consequently, thresholding on $T_n(j^n)$ can discard job lists with smaller optimal makespan while retaining job lists with strictly larger optimal makespan.
- **Lean 4 witness**: `Papers.arxiv_2401_15677.erratum_threshold_set_not_optimal` in `Papers/arxiv-2401.15677/SecondOrder.lean`. On $m = 2$ unit-speed machines ($v = (1, 1)$), $\mathcal{J} = \{0, 1, 2\}$ with unit-speed processing times $T = (0, 4, 5)$, i.i.d. marginal weights $(1/100, 1/2, 49/100)$, $n = 4$, and $\varepsilon := \Pr(\mathrm{SPAN}(\phi_4^{\mathrm{opt}}, J^4) > 9) \in (0, 1)$:
  - The job list $(0, 5, 5, 5)$ has $T_4 = 15$ and $\mathrm{SPAN}(\phi_4^{\mathrm{opt}}, (0, 5, 5, 5)) = 10$, whereas $(4, 4, 5, 5)$ has $T_4 = 18$ and $\mathrm{SPAN}(\phi_4^{\mathrm{opt}}, (4, 4, 5, 5)) = 9$.
  - The threshold quantity satisfies $4 v_{\mathrm{sum}} R_4^+(\varepsilon) = 18$, so $S_4^* = \{j^4 \mid T_4(j^4) > 18\}$ leaves $(0, 5, 5, 5)$ un-discarded and incurs $\mathrm{COST}(\phi_4^{\mathrm{opt}}, S_4^*) = 10$.
  - By contrast, discarding $S_4^{\mathrm{true}} := \{j^4 \mid \mathrm{SPAN}(\phi_4^{\mathrm{opt}}, j^4) > 9\}$ satisfies $\Pr(S_4^{\mathrm{true}}) = \varepsilon$ and achieves $\mathrm{optCostUnderError}_4(\varepsilon) \le 9 < 10 \le \mathrm{COST}(\phi_4^{\mathrm{opt}}, S_4^*)$.
- **Formalized statement**: The minimum error-constrained cost $\mathrm{optCostUnderError}_n(\varepsilon)$ is attained by thresholding $\mathrm{SPAN}(\phi_n^{\mathrm{opt}}, j^n)$ (and exists by finiteness of $\mathcal{J}^n$, proved in `ProbSchedulingProblem.exists_isOptimalErrorSchedule`), while $S_n^*$ still satisfies the two-sided sandwich
  $$n R_n^+(\varepsilon) \le \mathrm{optCostUnderError}_n(\varepsilon) \le \mathrm{COST}(\phi_n^{\mathrm{opt}}, S_n^*) \le n R_n^+(\varepsilon) + \frac{T_{\max}}{v_{\min}}$$
  (`ProbSchedulingProblem.mul_upperSpecQuantileRate_bounds`), which suffices to establish Theorem 2.

### 2. Asymptotic Remainder Order $+\Theta(1)$ vs. $+O(1)$ in Theorem 2

- **Source location**: `arXiv:2401.15677v1`, Section 1 (`Introduction_modi.tex`, line 174) and Section 6 (`Second-order_asymptotics.tex`, Theorem 2 on line 18 and equations on lines 90–101).
- **Statement in source**: Theorem 2 states that for any i.i.d. scheduling problem,
  $$\mathrm{COST}(\phi_n^{\mathrm{opt}}, S_n^{\mathrm{opt}}) = \frac{n}{v_{\mathrm{sum}}}\mathbf{E}[T(J)] - \frac{\sqrt{V(\mathcal{S}_m) n}}{v_{\mathrm{sum}}}\Phi^{-1}(\varepsilon) + \Theta(1).$$
- **Note**: Under the standard two-sided Landau convention $f(n) = \Theta(1)$ (meaning $c_1 \le |f(n)| \le c_2$ for constants $0 < c_1 \le c_2$ and all sufficiently large $n$), the remainder need not be bounded away from zero, even when $V(\mathcal{S}_m) > 0$. Because $T(j) \in \mathbb{N}$ is integer-valued and $\Phi^{-1}(1/2) = 0$, the exact optimal cost can coincide with the leading term $\frac{n}{v_{\mathrm{sum}}}\mathbf{E}[T(J)]$ along an infinite subsequence of $n$.
- **Lean 4 witness**: `Papers.arxiv_2401_15677.erratum_theta_remainder_vanishes_even` in `Papers/arxiv-2401.15677/SecondOrder.lean`. On $m = 1$ unit-speed machine ($v_1 = 1$), $\mathcal{J} = \{0, 1\}$ with $T = (0, 1)$, uniform Bernoulli marginal distribution ($V(\mathcal{S}_1) = 1/4 > 0$), and $\varepsilon = 1/2$, symmetry of the binomial distribution yields $\mathrm{optCostUnderError}_{2k}(1/2) = k$ for every integer $k \ge 1$, matching $\frac{2k}{1} \cdot \frac{1}{2} - \frac{\sqrt{(1/4) \cdot 2k}}{1} \Phi^{-1}(1/2) = k$ with zero remainder.
- **Formalized statement**: For every i.i.d. scheduling problem and every $\varepsilon \in (0, 1)$, the remainder is uniformly bounded ($O(1)$): there exists a constant $C \ge 0$ such that for all $n \ge 1$,
  $$\left|\mathrm{COST}(\phi_n^{\mathrm{opt}}, S_n^{\mathrm{opt}}) - \left(\frac{n}{v_{\mathrm{sum}}}\mathbf{E}[T(J)] - \frac{\sqrt{V(\mathcal{S}_m) n}}{v_{\mathrm{sum}}}\Phi^{-1}(\varepsilon)\right)\right| \le C$$
  (`ProbSchedulingProblem.second_order_optCostUnderError_of_iid` and `ProbSchedulingProblem.second_order_isOptimalErrorSchedule_of_iid`).

### 3. Unichain / Unique Stationary Distribution Assumption for Markovian Job Processes

- **Source location**: `arXiv:2401.15677v1`, Section 4 (`Proof_Expectation.tex`, Proposition 2, lines 32–38), Section 5 (`Characterization_E.tex`, Corollary 5, lines 146–150), and Appendix A (`Converse.tex`, Remark 1, lines 23–26).
- **Statement in source**: The paper states Proposition 2, Corollary 5, and Remark 1 for a Markovian scheduling problem assuming existence of a stationary distribution $\pi$ ("the stationary distribution"), invoking the ergodic theorem for Markov chains to conclude $\frac{1}{n v_{\mathrm{sum}}} T_n(J^n) \to \frac{1}{v_{\mathrm{sum}}}\mathbf{E}_\pi[T(J)]$ almost surely and in probability.
- **Note**: For a reducible finite-state Markov chain with multiple closed communicating classes, the stationary distribution is not unique and Cesàro averages depend on which absorbing class the chain enters rather than converging to a single deterministic constant $\mathbf{E}_\pi[T(J)]$. The sharp ergodic hypothesis on a finite state space is that the transition kernel $\kappa$ is unichain (`κ.IsUnichain`), which is equivalent to uniqueness of the stationary probability measure and strictly generalizes irreducibility.
- **Lean 4 witness**: `Papers.arxiv_2401_15677.exampleMixtureNoStrongConverse_reducible_markov_counterexample` in `Papers/arxiv-2401.15677/StrongConverse.lean`. On $\mathcal{J} = \{0, 1\}$ with unit-speed processing times $T = (0, 1)$, one unit-speed machine ($v_1 = 1$), the reducible identity transition kernel $\kappa = \mathrm{id}$, and the stationary initial distribution $\nu = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$, the resulting process is Markovian with stationary law $\nu$, yet $\bar{E}(\mathcal{S}_1) = 1 \neq \frac{1}{2} = \mathbf{E}_\nu[T(J)] / v_{\mathrm{sum}}$ and the strong converse property fails.
- **Formalized statement**: Proposition 2, Corollary 5, and Remark 1 are formalized under `κ.IsUnichain` (and equivalently under `∃! π, IsProbabilityMeasure π ∧ κ.Invariant π`, as well as the irreducible and stochastic-matrix specializations) in `Papers/arxiv-2401.15677/Markov.lean` and `Papers/arxiv-2401.15677/StrongConverse.lean`.

## Source & Attribution

- **Title**: *A probabilistic analysis on general probabilistic scheduling problems*
- **Author(s)**: Daiki Suruga
- **Copyright**: Copyright © 2024 Daiki Suruga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.15677 (`arXiv:2401.15677v1`); DOI: https://doi.org/10.1109/ISIT57864.2024.10619582; arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

The source preprint (`arXiv:2401.15677v1`, compiled from `Main.tex` and its active inputs `Abstract.tex`, `Introduction_modi.tex`, `Preliminaries.tex`, `Lemmas.tex`, `Proof_Expectation.tex`, `Characterization_E.tex`, `Second-order_asymptotics.tex`, and `Converse.tex`) studies $m$-machine uniform parallel-machine scheduling problems $\mathcal{S}_m = (\mathcal{J}, T, \mathcal{V}, \mathcal{P})$ with unit-speed job processing times $T : \mathcal{J} \to \mathbb{N}$, positive machine speeds $v_i > 0$, and general (possibly non-i.i.d.) probability distributions $P_{\mathcal{J}^n}$ on $n$-job lists $\mathcal{J}^n$. Allowing a vanishing-probability discard set $S_n \subsetneq \mathcal{J}^n$, the worst-case cost is

$$\mathrm{COST}(\phi_n, S_n) = \max_{j^n \in \mathcal{J}^n \setminus S_n} \mathrm{SPAN}(\phi_n, j^n).$$

All definitions, lemmas, propositions, theorems, corollaries, and remarks in the compiled paper are formalized under standard Lean axioms:

1. **Deterministic Uniform Parallel-Machine Makespan Foundations** (`PaperLib.Optimization.Scheduling.UniformMachine`):
   - Machine loads `Scheduling.uniformMachineLoad`, makespan `Scheduling.uniformMakespan`, optimal allocation `Scheduling.IsOptimalUniformAlloc`, and optimal makespan `Scheduling.optimalUniformMakespan`.
   - Total-work lower bound (`Scheduling.sum_div_sum_le_uniformMakespan`), constructive single-job exchange upper bound (`Scheduling.exists_uniformMakespan_le_sum_div_sum_add`), ceiling-division uniform bounds (`Scheduling.card_div_card_mul_le_optimalUniformMakespan`, `Scheduling.optimalUniformMakespan_le_card_div_card_add_one_mul`), and active heterogeneous-machine and non-monotonicity witnesses.

2. **Problem Formulation & Spectral Rates** (`Papers.arxiv_2401_15677.Defs`):
   - `ProbSchedulingProblem` (representing $\mathcal{S}_m = (\mathcal{J}, T, \mathcal{V}, \mathcal{P})$ over nonempty finite job and machine types with `Measure (Fin n → J)` probability distributions) and `ProbSchedulingProblem.ofIID`.
   - Makespan `span`, optimal makespan `optSpan`, optimal scheduler `optScheduler`, worst-case cost `cost`, upper spectral rate `upperSpecRate` ($\bar{E}(\mathcal{S}_m)$, Definition 3), lower spectral rate `lowerSpecRate` ($\underline{E}(\mathcal{S}_m)$), rate achievability `IsAchievableRate` (Definition 4), optimal achievable rate `optRate` ($R(\mathcal{S}_m)$, Definition 5), and the inequality `lowerSpecRate_le_upperSpecRate`.

3. **Fundamental Bounds & Average-Case Expectation** (`Papers.arxiv_2401_15677.BasicBounds`):
   - Lemma 1 & Corollary 1 (`inv_mul_cost_opt_bounds`, `tMin_div_card_mul_vMax_le_optRate`, `optRate_le_tMax_div_card_mul_vMin`).
   - Lemma 2 & Lemma 3 (`optSpan_le_totalProcTime_div_vSum_add`, `exists_scheduler_span_le_totalProcTime_div_vSum_add`, `totalProcTime_div_vSum_le_span`).
   - General asymptotic expectation identity (`limsup_inv_mul_integral_optSpan`, Eq. (6)) and i.i.d. average-case convergence (`tendsto_inv_mul_integral_optSpan_of_iid`, Proposition 1).

4. **Information-Spectrum Rate Characterization & Mixtures** (`Papers.arxiv_2401_15677.RateCharacterization`):
   - Theorem 1 (`upperSpecRate_eq_optRate`, `optRate_eq_upperSpecRate`): $\bar{E}(\mathcal{S}_m) = R(\mathcal{S}_m)$ for arbitrary non-i.i.d. job distributions.
   - Corollary 2 (`upperSpecRate_of_iid`, `optRate_of_iid`): $\bar{E}(\mathcal{S}_m) = R(\mathcal{S}_m) = \mathbf{E}_J[T(J)] / v_{\mathrm{sum}}$ in the i.i.d. scenario via the strong law of large numbers.
   - Corollaries 3 & 4 (`upperSpecRate_of_two_iid_mixture`, `upperSpecRate_of_countable_mixture`): exact formulas for two-component i.i.d. mixtures and countable mixtures of general processes.
   - Worst-case vs. optimal rate separation (`optRate_lt_inv_mul_sSup_optSpan_of_iid`).

5. **Markovian Job Distributions** (`Papers.arxiv_2401_15677.Markov`):
   - Time-homogeneous Markov chain job distributions `IsMarkovDist` and constructor `ProbSchedulingProblem.ofMarkov`.
   - Ergodic theorem for finite unichain (and irreducible) Markov chains (`tendsto_prob_normTotalProcTime_sub_stationary_zero`), yielding Proposition 2 (`tendsto_inv_mul_integral_optSpan_of_markov_unichain`) and Corollary 5 (`upperSpecRate_of_markov_unichain`, `optRate_of_markov_unichain`).

6. **Strong Converse Theorem** (`Papers.arxiv_2401_15677.StrongConverse`):
   - Strong converse predicate `HasStrongConverse` (Definition 6) and exact necessary and sufficient condition $\bar{E}(\mathcal{S}_m) = \underline{E}(\mathcal{S}_m)$ (`hasStrongConverse_iff_upperSpecRate_eq_lowerSpecRate`, Theorem 3).
   - Verification for i.i.d. and unichain Markov distributions (`hasStrongConverse_of_iid`, `hasStrongConverse_of_markov_unichain`) and explicit mixture / reducible-Markov counterexamples where the strong converse fails (`exampleMixtureNoStrongConverse_not_hasStrongConverse`, `exampleMixtureNoStrongConverse_reducible_markov_counterexample`, Remark 1).

7. **Second-Order Gaussian Asymptotics & Formalization-Note Witnesses** (`Papers.arxiv_2401_15677.BerryEsseen`, `Papers.arxiv_2401_15677.GaussianQuantile`, `Papers.arxiv_2401_15677.SecondOrder`):
   - Sharp i.i.d. Berry–Esseen inequality with universal constant `1` (`sSup_abs_measureReal_iid_sum_lt_sub_cdf_gaussianReal_le_one`, `sSup_abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_one`, Eq. (19)), supported by two-sided Prawitz smoothing in `Papers.arxiv_2401_15677.BerryEsseenAux`.
   - Upper-tail quantiles `upperTailQuantile`, local Lipschitz stability of the standard normal quantile `stdNormalQuantile_lipschitzOn`, constant-`1` upper-tail Berry–Esseen bound `abs_measureReal_sum_gt_sub_cdf_gaussianReal_le`, and Berry–Esseen upper-tail quantile asymptotics `exists_abs_upperTailQuantile_sum_sub_le`.
   - Error-constrained optimal scheduling `IsOptimalErrorSchedule`, minimum cost `optCostUnderError`, two-sided sandwich `mul_upperSpecQuantileRate_bounds` (Eqs. (17)–(18)), and the uniform $O(1)$ second-order Gaussian expansion `second_order_optCostUnderError_of_iid` and `second_order_isOptimalErrorSchedule_of_iid` (Theorem 2).
   - Compiling counterexamples `erratum_threshold_set_not_optimal` and `erratum_theta_remainder_vanishes_even` (see `## Formalization Notes`).

## Section-to-Module Mapping

| Source Section (`arXiv:2401.15677v1`) | Lean Module |
|:--- |:--- |
| Deterministic uniform-machine preliminaries | `PaperLib.Optimization.Scheduling.UniformMachine` |
| Section 2 (`Preliminaries.tex`, Definitions 3–5) | `Papers.arxiv_2401_15677.Defs` |
| Section 3 (`Lemmas.tex`, Lemma 1, Corollary 1, Lemmas 2–3) | `Papers.arxiv_2401_15677.BasicBounds` |
| Section 4 (`Proof_Expectation.tex`, Eq. (6), Proposition 1) | `Papers.arxiv_2401_15677.BasicBounds` |
| Section 4 & Section 5 (`Proof_Expectation.tex` Prop. 2; `Characterization_E.tex` Cor. 5) | `Papers.arxiv_2401_15677.Markov` |
| Section 5 (`Characterization_E.tex`, Theorem 1, Corollaries 2–4; `Introduction_modi.tex`) | `Papers.arxiv_2401_15677.RateCharacterization` |
| Section 6 (`Second-order_asymptotics.tex`, Eq. (19), Berry–Esseen theorem) | `Papers.arxiv_2401_15677.BerryEsseenAux`, `Papers.arxiv_2401_15677.BerryEsseen` |
| Section 6 (`Second-order_asymptotics.tex`, Eqs. (17)–(18), Theorem 2) | `Papers.arxiv_2401_15677.GaussianQuantile`, `Papers.arxiv_2401_15677.SecondOrder` |
| Appendix A (`Converse.tex`, Definition 6, Theorem 3, Remark 1) | `Papers.arxiv_2401_15677.StrongConverse` |
| Top-level export umbrella | `Papers.arxiv_2401_15677` |
