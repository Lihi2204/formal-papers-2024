# Submodular Information Selection for Hypothesis Testing with Misclassification Penalties

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, problem formulations, lemmas, theorems,
corollaries, algorithms, and analytical examples in `arXiv:2405.10930v3`.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Jayanth Bhargav, Mahsa
Ghasemi, and Shreyas Sundaram, *"Submodular Information Selection for Hypothesis Testing with
Misclassification Penalties"* (`arXiv:2405.10930v3`, `main.tex`).
Each item cites the compiled location in `arXiv:2405.10930v3`, references a compiling
counterexample on genuine model carriers under the paper's standing assumptions, and points to the
amended theorem proved in `Papers/arxiv_2405_10930/`.

### 1. Theorem 2 (Section 2, Appendix A.1) and Corollary 3 (Section 2, Appendix A.2): Signed Hoeffding Exponent, Joint Log-Ratio Bound, Simultaneous Tail Bound, and Off-Diagonal KL Minimum

- **Compiled statement**: Theorem 2(b) states that under Assumption 1 and a uniform prior, for any
  $\delta, \epsilon \in [0, 1]$ and single-source log-likelihood ratio bound $L$ from Equation (1),
  with probability at least $1 - \delta$, for all
  $t > N(\delta, \epsilon, L) = \lceil \frac{2L^2}{\epsilon^2} \log \frac{2}{\delta} \rceil$ and
  all $\theta_q \notin F_{\theta_p}(\mathcal{I})$,
  $\mu_t^{\mathcal{I}}(\theta_q) \le \exp(-t |K(\theta_p, \theta_q) - \epsilon|)$. Corollary 3
  (Equation (6)) states that for $\mu_{th} \in (0, 1)$, there exist $\delta, \epsilon \in [0, 1]$
  guaranteeing $\mu_t^{\mathcal{I}}(\theta_q) \le \mu_{th}$ for all $t > \tilde{N}$ with
  denominator $\min_{\theta_p, \theta_q \in \Theta} |K(\theta_p, \theta_q) - \epsilon|$.
- **Note**:
  1. When $\epsilon > 2 K(\theta_p, \theta_q)$ (with $\epsilon \in (0, 1]$ and
     $K(\theta_p, \theta_q) < 1/2$), the unsigned exponent
     $|K(\theta_p, \theta_q) - \epsilon| = \epsilon - K(\theta_p, \theta_q)$ strictly exceeds the
     almost-sure asymptotic decay rate $K(\theta_p, \theta_q)$ of $\mu_t^{\mathcal{I}}(\theta_q)$,
     so the inequality $\mu_t^{\mathcal{I}}(\theta_q) \le \exp(-t |K(\theta_p, \theta_q) - \epsilon|)$
     eventually fails almost surely and cannot hold for all $t > N$ for any finite $N \in \mathbb{N}$.
     Hoeffding concentration yields the signed rate $K(\theta_p, \theta_q) - \epsilon$ (which
     decays exponentially when $0 < \epsilon < K(\theta_p, \theta_q)$).
  2. Each per-step joint log-likelihood ratio $\eta_k^{\mathcal{I}}(\theta_q)$ sums $|\mathcal{I}|$
     per-source log-likelihood ratios bounded by $L$, so its Hoeffding half-width is
     $L_{\mathcal{I}} = |\mathcal{I}| L$ rather than $L$, and $\delta, \epsilon$ must be strictly
     positive. Moreover, $N(\delta, \epsilon, |\mathcal{I}| L)$ bounds a single time step $t$ and
     hypothesis $\theta_q$, whereas simultaneous validity over all $t \ge M$ and all
     $\theta_q \notin F_{\theta_p}(\mathcal{I})$ uses a geometric-series union bound over $t$ and
     $\theta_q$.
  3. In Corollary 3, minimizing over all pairs $\theta_p, \theta_q \in \Theta$ includes
     $\theta_q \in F_{\theta_p}(\mathcal{I})$ where $K(\theta_p, \theta_q) = 0$ (and existential
     quantification over $\delta \in [0, 1]$ would be vacuous at $\delta = 1$); restricting the KL
     minimum to non-equivalent pairs $\theta_q \notin F_{\theta_p}(\mathcal{I})$ yields universal
     sample-complexity bounds for all $\delta \in (0, 1)$ and $\epsilon \in (0, K_{\min})$.
- **Counterexample & repaired declarations**:
  - Counterexample: `Papers.arxiv_2405_10930.exists_unsigned_kl_exponent_counterexample`
    (`Papers/arxiv_2405_10930/BayesianConvergence.lean`) exhibits strictly positive binary PMFs on
    $\Theta = \mathrm{Fin}\,2$, $\mathcal{D} = \mathrm{Fin}\,1$, $O_0 = \mathrm{Fin}\,2$ with exact
    bound $L = \log(5/4)$, $\delta = 1/2 \in (0, 1)$, and $\epsilon = 3/4 \in (0, 1)$ such that the
    event in Theorem 2(b) has probability $0 < 1 - \delta$ for every $N \in \mathbb{N}$.
  - Repairs: `Papers.arxiv_2405_10930.bayesBelief_fixedTime_exp_bound`,
    `Papers.arxiv_2405_10930.bayesBelief_simultaneous_exp_bound`,
    `Papers.arxiv_2405_10930.bayesBelief_coroThreshold`,
    `Papers.arxiv_2405_10930.bayesBelief_fixedTime_coroThreshold`, and
    `Papers.arxiv_2405_10930.bayesBelief_eventually_le_threshold`
    (`Papers/arxiv_2405_10930/BayesianConvergence.lean`).

### 2. Lemma 7 (Section 2.1, Appendix A.3): Off-Diagonal Condition in $\underline{\xi}$ and $|\Theta| = 2$ Equality Case

- **Compiled statement**: Equation (8) in Lemma 7 (and its restatement in Equation (28) of
  Appendix A.3) defines
  $\underline{\xi} = \min_{\theta_p \in \Theta} (\min_{\theta_i, \theta_j \in \Theta} |\xi_{pi} - \xi_{pj}|)$
  over all $\theta_i, \theta_j \in \Theta$, and the proof in Appendix A.3 states that under
  Assumption 2, $0 < \underline{\xi} < 1$ and $0 < \overline{\xi} < 1$.
- **Note**: Including diagonal pairs $\theta_i = \theta_j$ forces $|\xi_{pi} - \xi_{pi}| = 0$
  and hence $\underline{\xi} = 0$ for every nonempty $\Theta$ and every penalty matrix $\Xi$. The
  proof of Lemma 7 (Appendix A.3) lower-bounds a strictly positive marginal gain where the
  maximizer changes from $\theta_q$ to a distinct $\theta_r \neq \theta_q$, which uses the
  off-diagonal minimum $\underline{\xi}_{\neq} = \min_{\theta_p} \min_{\theta_i \neq \theta_j} |\xi_{pi} - \xi_{pj}|$
  for $|\Theta| \ge 2$. In addition, when $|\Theta| = 2$, the unique zero-diagonal row-stochastic
  matrix $\Xi = \begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}$ satisfies Assumption 2 with
  $\underline{\xi}_{\neq} = \overline{\xi} = 1$ and ratio $1$ (strict inequality $< 1$ holds for
  $|\Theta| \ge 3$).
- **Counterexample & repaired declarations**:
  - Counterexamples: `Papers.arxiv_2405_10930.unrestricted_penalty_floor_eq_zero` and
    `Papers.arxiv_2405_10930.exists_isPenaltyMatrix_penaltyRatio_eq_one`
    (`Papers/arxiv_2405_10930/WeakSubmodularity.lean`).
  - Repairs: `Papers.arxiv_2405_10930.penaltyFloor_pos_of_distinct`,
    `Papers.arxiv_2405_10930.penaltyCeil_lt_one_of_three_le`,
    `Papers.arxiv_2405_10930.hasSubmodularityRatio_maxPenaltyUtility`, and
    `Papers.arxiv_2405_10930.le_submodularityRatio_maxPenaltyUtility`
    (`Papers/arxiv_2405_10930/WeakSubmodularity.lean`).

### 3. Theorem 9 (Section 2.1, Appendix A.5): Non-Uniform Source Costs vs. Unit-Cost Set-Cover Factor

- **Compiled statement**: For arbitrary positive source costs $c_i > 0$ (Section 2, Problem 1,
  Algorithm 1), Theorem 9 bounds the cost of Algorithm 1's output $\mathcal{I}_g$ by
  $c(\mathcal{I}_g) \le \left(1 + \frac{1}{\gamma} \log \frac{z(\mathcal{D}) - z(\emptyset)}{z(\mathcal{D}) - z(\mathcal{I}_g^{T-1})}\right) c(\mathcal{I}^*)$.
- **Note**: Appendix A.5 substitutes $k = c(\mathcal{I}_g)$ and $k^*(C) = c(\mathcal{I}^*)$ into
  Theorem 9 of Das and Kempe (2018), which is a cardinality (unit-cost) set-cover theorem where
  the final greedy element costs $1 \le |\mathcal{I}^*|$. Under non-uniform positive costs
  $c_i > 0$, the final density-greedy step satisfies $c_{j_{T-1}} \le c(\mathcal{I}^*) / \gamma$,
  giving the general weighted bound
  $\frac{1}{\gamma} \left(1 + \log \frac{z(\mathcal{D}) - z(\emptyset)}{z(\mathcal{D}) - z(\mathcal{I}_g^{T-1})}\right) c(\mathcal{I}^*)$
  for $T \ge 1$ (while the factor $1 + \frac{1}{\gamma} \log(\cdots)$ holds when all source costs
  are equal, $c_i = c_0 > 0$, or when $\gamma = 1$ as in Corollary 14).
- **Counterexample & repaired declarations**:
  - Counterexample: `Papers.arxiv_2405_10930.exists_mcisGreedy_nonuniform_cost_counterexample`
    (`Papers/arxiv_2405_10930/GreedyGuarantees.lean`) constructs a three-state, three-source MCIS
    instance ($\Theta = \mathrm{Fin}\,3$, $\mathcal{D} = \mathrm{Fin}\,3$, $O_i = \mathrm{Fin}\,2$)
    satisfying Assumptions 1 and 2 with costs $c = (1, 1, 5/2)$ where $\mathcal{I}^* = \{0, 1\}$
    has optimal cost $2$, Algorithm 1 selects $\mathcal{I}_g = \{2\}$ in $T = 1$ step with cost
    $5/2$, and $\left(1 + \frac{1}{\gamma} \log \frac{z(\mathcal{D}) - z(\emptyset)}{z(\mathcal{D}) - z(\mathcal{I}_g^0)}\right) c(\mathcal{I}^*) = 2 < 5/2$.
  - Repairs: `Papers.arxiv_2405_10930.mcisGreedySet_cost_le_weighted`,
    `Papers.arxiv_2405_10930.mcisGreedySet_cost_le_uniform`,
    `Papers.arxiv_2405_10930.mcisGreedySet_cost_eq_zero_of_time_zero`, and
    `Papers.arxiv_2405_10930.mcisGreedySet_highProb_guarantee`
    (`Papers/arxiv_2405_10930/GreedyGuarantees.lean`).

### 4. Algorithm 2 and Theorem 11 (Section 3, Appendix A.7): One-Step Budget Overshoot

- **Compiled statement**: Algorithm 2 iterates `while t <= K`, selecting the maximum
  marginal-gain-per-cost element $j$ and updating $t \gets t + c_j$. Theorem 11 states that
  Algorithm 2 returns a solution $\mathcal{I}_K$ to the MPIS problem (Equation (11), which imposes
  the knapsack constraint $\sum_{i \in \mathcal{I}} c_i \le K$) satisfying
  $\Lambda(\mathcal{I}_K) \ge (1 - e^{-\gamma}) \Lambda(\mathcal{I}_K^*) + e^{-\gamma} \Lambda(\emptyset)$.
- **Note**: Because the loop guard `t <= K` is evaluated prior to adding $c_j$, whenever
  $\sum_{i \in \mathcal{D}} c_i > K$ Algorithm 2 adds one item that crosses the budget $K$, yielding
  $K < c(\mathcal{I}_K) \le K + \max_{i \in \mathcal{D}} c_i$. Under uniform positive costs
  $c_i = c_0 \le K$ (or for the submodular total-penalty objective of Corollary 14 via knapsack
  enumeration), strictly budget-feasible greedy selection achieves the $(1 - e^{-\gamma})$ (resp.
  $1 - e^{-1}$) utility guarantee without exceeding $K$.
- **Counterexample & repaired declarations**:
  - Counterexample: `Papers.arxiv_2405_10930.exists_mpisGreedy_budget_overshoot_counterexample`
    (`Papers/arxiv_2405_10930/GreedyGuarantees.lean`) constructs an MPIS instance
    ($\Theta = \mathrm{Fin}\,3$, $\mathcal{D} = \mathrm{Fin}\,2$, $O_i = \mathrm{Fin}\,2$)
    satisfying Assumptions 1 and 2 with costs $c = (1, 3/2)$ and budget $K = 1$ where Algorithm 2
    selects a set of cost $\ge 3/2 > K$.
  - Repairs: `Papers.arxiv_2405_10930.mpisGreedySet_utility_approx`,
    `Papers.arxiv_2405_10930.mpisGreedySet_cost_le_add_max`,
    `Papers.arxiv_2405_10930.mpisUniformGreedySet_feasible`,
    `Papers.arxiv_2405_10930.mpisUniformGreedySet_approx`,
    `Papers.arxiv_2405_10930.mpisGreedySet_highProb_guarantee`
    (`Papers/arxiv_2405_10930/GreedyGuarantees.lean`), and
    `Papers.arxiv_2405_10930.mmpisKnapsackEnumSet_feasible`,
    `Papers.arxiv_2405_10930.mmpisKnapsackEnumSet_approx`
    (`Papers/arxiv_2405_10930/TotalPenaltyMetric.lean`).

## Source & Attribution

- **Title**: *Submodular Information Selection for Hypothesis Testing with Misclassification Penalties*
- **Author(s)**: Jayanth Bhargav, Mahsa Ghasemi, Shreyas Sundaram
- **Copyright**: Copyright © 2024 Jayanth Bhargav, Mahsa Ghasemi, Shreyas Sundaram (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.10930 (`arXiv:2405.10930v3`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized declarations live in `namespace Papers.arxiv_2405_10930` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems
and no unproved conjecture hypotheses.

- **Formalized mathematical content**: Section 2 (observation model, Assumption 1, Definition 1 of
  observational equivalence sets, Theorem 2, Corollary 3, Problem 1 / MCIS, Definition 4 on
  monotonicity, Definition 5 and Remark 6 on submodularity ratios, Assumption 2, Lemma 7, Lemma 8,
  Algorithm 1, Theorem 9, Corollary 10), Section 3 (Problem 2 / MPIS, Algorithm 2, Theorem 11,
  Corollary 12), Section 4 (total misclassification penalty $\rho_{\theta_p}$, Problem 3 / M-MCIS,
  Problem 4 / M-MPIS, Lemma 13, Corollary 14), Appendix A (all proofs), and Appendix B (worked
  example on zero submodularity ratio).
- **Statement repairs**: Where compiled statements in `arXiv:2405.10930v3` require boundary or
  scaling refinements (signed Hoeffding exponent and joint log-ratio scale in Theorem 2 /
  Corollary 3, off-diagonal pair restriction in Lemma 7, general-weight vs. uniform-cost greedy
  set-cover factor in Theorem 9, and one-step budget overshoot vs. budget-feasible greedy variants
  in Algorithm 2 / Theorem 11), `## Formalization Notes` documents each discrepancy alongside a compiling
  counterexample on genuine carriers and the corresponding amended theorem.
- **Empirical simulation boundary**: Section 5 (Figure 1) and Appendix C report numerical Monte
  Carlo simulations and histograms on randomly sampled synthetic instances and contain no
  additional mathematical propositions.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2405_10930/ObservationModel.lean` | Product likelihoods `jointLikelihood` and `jointMeasure`, KL divergence `klDivHyp` / `klDivReal`, observational equivalence sets `obsEquivSet` ($F_\theta(\mathcal{I}) = \bigcap_{i \in \mathcal{I}} F_\theta(\{i\})$), trajectory product measure `obsMeasure`, and uniform log-likelihood ratio bound existence `exists_pos_logLikelihoodRatio_bound`. |
| `Papers/arxiv_2405_10930/BayesianConvergence.lean` | Bayesian belief recursion `bayesBelief` under `uniformPrior`, log-belief ratio identity `bayesBelief_eq_mul_exp_uniform`, Theorem 2(a) (`bayesBelief_eq_of_mem_obsEquivSet`), amended Theorem 2(b) (`bayesBelief_fixedTime_exp_bound`, `bayesBelief_simultaneous_exp_bound`), amended Corollary 3 (`bayesBelief_coroThreshold`, `bayesBelief_fixedTime_coroThreshold`, `beliefSampleThreshold`, `bayesBelief_eventually_le_threshold`), strong-law convergence `tendsto_empiricalKL_ae`, and almost-sure asymptotic belief limits `tendsto_bayesBelief_of_not_mem_obsEquivSet` and `tendsto_bayesBelief_of_mem_obsEquivSet`. |
| `Papers/arxiv_2405_10930/WeakSubmodularity.lean` | Penalty matrix predicates `IsPenaltyMatrix` and `HasDistinctRowPenalties`, worst-case penalty `maxMisclassPenalty` and utility `maxPenaltyUtility`, Problem 1 (`IsMCISFeasible`, `IsMCISOptimal`, `mcisCoverObj`), Lemma 8 (`isMCISFeasible_iff_mcisCoverObj_eq`), Problem 2 (`IsMPISFeasible`, `IsMPISOptimal`, `mpisUtility`, `isMPISOptimal_iff_max_mpisUtility`), and amended Lemma 7 (`penaltyFloor`, `penaltyCeil`, `penaltyRatio`, `hasSubmodularityRatio_maxPenaltyUtility`, `le_submodularityRatio_maxPenaltyUtility`, `hasSubmodularityRatio_mcisCoverObj`, `hasSubmodularityRatio_mpisUtility`). |
| `Papers/arxiv_2405_10930/GreedyGuarantees.lean` | Submodularity-ratio properties (`submodularityRatio_mem_Icc_of_monotone`, `isSubmodular_iff_one_le_submodularityRatio_univ`), Algorithm 1 (`mcisGreedySet`), Theorem 9 (`mcisGreedySet_cost_le_weighted`, `mcisGreedySet_cost_le_uniform`, `mcisGreedySet_highProb_guarantee`), Corollary 10 (`mcisGreedySet_asymptotic_guarantee`), Algorithm 2 (`mpisGreedySet` and uniform-cost `mpisUniformGreedySet`), Theorem 11 (`mpisGreedySet_utility_approx`, `mpisGreedySet_cost_le_add_max`, `mpisUniformGreedySet_approx`, `mpisGreedySet_highProb_guarantee`), and Corollary 12 (`mpisGreedySet_asymptotic_guarantee`). |
| `Papers/arxiv_2405_10930/TotalPenaltyMetric.lean` | Total misclassification penalty `totalMisclassPenalty` ($\rho_{\theta_p}$) and utility `totalPenaltyUtility` ($g_{\theta_p}$), Problem 3 (`IsMMCISFeasible`, `IsMMCISOptimal`, `mmcisCoverObj`), Problem 4 (`IsMMPISOptimal`, `mmpisUtility`), Lemma 13 (`marginalReturn_totalPenaltyUtility_eq_sum_sdiff`, `totalPenaltyUtility_isSubmodular`), Corollary 14 (`mmcisGreedySet_cost_le`, `mmcisGreedySet_highProb_guarantee`, `mmpisGreedySet_utility_approx`, `mmpisKnapsackEnumSet_approx`, `mmpisKnapsackEnumSet_highProb_guarantee`), and Appendix B worked example (`example1_submodularityRatio_eq_zero`, `example1_totalPenaltyUtility_isSubmodular`). |
| `Papers/arxiv_2405_10930.lean` | Top-level umbrella exporting all five paper modules. |

Supporting general weak-submodular closure and weighted/knapsack greedy approximation results are
developed in `PaperLib/Optimization/SubmodularityRatio/Closure.lean` and
`PaperLib/Optimization/SubmodularityRatio/WeightedGreedy.lean`.
