# Risk-Calibrated Human-Robot Interaction via Set-Valued Intent Prediction (`arXiv:2403.15959v1`)

Lean 4 (`v4.36.0`) formalization of Justin Lidard, Hang Pham, Ariel Bachman, Bryan Boateng, and Anirudha Majumdar, *Risk-Calibrated Human-Robot Interaction via Set-Valued Intent Prediction* (`arXiv:2403.15959v1`).

## Formalization Notes

All notes below refer strictly to the compiled LaTeX source of `arXiv:2403.15959v1` (`main.tex`, including `subtex/formulation2.tex`, `subtex/approach.tex`, and `subtex/appendix.tex`). Each item is paired with a compiling counterexample on genuine Euclidean/probability carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2403_15959/ErrataCounterexamples.lean) and the corresponding amended statement in [`SingleStep.lean`](Papers/arxiv_2403_15959/SingleStep.lean) or [`MultiStep.lean`](Papers/arxiv_2403_15959/MultiStep.lean).

---

### 1. Lower-Tail Hoeffding KL Branch in Eq. (15) (`subtex/approach.tex:68`)

- **Compiled source claim**: Eq. (15) (`subtex/approach.tex:68`) defines the $j$-th Hoeffding–Bentkus calibration $p$-value as
  $$p^j = \min\Bigl(\exp\bigl(-M h_1(\max(\hat R^j, \alpha), \alpha)\bigr),\; e \hat{\Phi}_{\alpha, n}^{\mathrm{Bin}}(\lceil n \hat R^j \rceil)\Bigr).$$
  (Note also the minor index typo $n$ vs. calibration sample size $M$ in the second branch.)
- **Mathematical issue**: Using $\max(\hat R^j, \alpha)$ rather than $\min(\hat R^j, \alpha)$ inside $h_1(\cdot, \alpha)$ evaluates the upper-tail KL divergence instead of the lower-tail KL divergence:
  1. Whenever $\hat R^j \le \alpha$ (the lower-tail rejection region), $\max(\hat R^j, \alpha) = \alpha$ gives $h_1(\alpha, \alpha) = 0$, so the Hoeffding exponential factor collapses identically to $1$ (`printedMaxHoeffdingBranch_eq_one_of_le`, `printedMaxHBPValue_of_le`).
  2. Conversely, when $\hat R^j > \alpha$ under a null hypothesis $R(\lambda^j, \theta^j) > \alpha$, the positive divergence $h_1(\hat R^j, \alpha) > 0$ drives the exponential branch well below $1$, permitting false rejections under the null and violating both finite-sample super-uniformity $\mathbb{P}(p^j \le u) \le u$ and $(1 - \delta)$-level FWER control.
- **Counterexample (`printedMaxHBPValue_counterexample`)**: On `EuclideanSpace ℝ (Fin 2) × Fin 2` with `M = 4`, $\alpha = 1 / 8$, $\delta = 1 / 4$, and a two-point probability measure giving `miscoverageRisk = 3 / 4 > 1 / 8`, the literal formula `printedMaxHBPValue` evaluates to $7 / 432 \le 1 / 4$ at interior empirical risk $\hat R = 3 / 4$. Thus
  $$\mathbb{P}^{\mathcal{D}^4}\bigl(p_{\mathrm{print}} \le 1 / 4\bigr) \ge \frac{27}{64} > \frac{1}{4},$$
  and the $(1 - \delta)$-level FWER coverage probability drops to $37 / 64 < 3 / 4 = 1 - \delta$.
- **Formalization**: Using $\min(\hat R^j, \alpha)$ in the Hoeffding lower-tail branch (`rcipHBPValue` via `ProbabilityTheory.hoeffdingBentkusPValue` in `PaperLib.Probability.Concentration.Bentkus`, matching Bates et al. 2021) restores exact finite-sample super-uniformity (`measureReal_rcipHBPValue_le`) and FWER control (`ltt_singleRisk_fwer`).

---

### 2. Omitted Sequential Stopping in Eq. (17) (`subtex/approach.tex:84`)

- **Compiled source claim**: After introducing fixed-sequence testing along ordered trajectories starting at each coarse-grid seed $j \in \mathcal{J}$ (`subtex/approach.tex:74-82`), Eq. (17) (`subtex/approach.tex:84`) writes the resulting valid parameter set as
  $$\hat{\Phi} := \{ \lambda^j, \theta^j : p^j \le \delta / |\mathcal{J}| \}.$$
- **Mathematical issue**: Taken literally without the branch-stopping condition that all preceding indices $m \in [j, l]$ along a branch from $j \in \mathcal{J}$ also reject ($p^m \le \delta / |\mathcal{J}|$), the display rejects every parameter in $\Phi$ whose individual $p$-value meets $\delta / |\mathcal{J}|$. When $|\mathcal{J}| < |\Phi|$, the Bonferroni correction denominator $|\mathcal{J}|$ is strictly smaller than the number of tested hypotheses $|\Phi|$, breaking $(1 - \delta)$-level FWER control even with valid super-uniform $p$-values.
- **Counterexample (`unstoppedCoarseGrid_fails_fwer`)**: On `EuclideanSpace ℝ (Fin 2) × Fin 2` with a two-parameter grid $\Phi = \{\varphi_0, \varphi_1\}$, single-seed grid $\mathcal{J} = \{0\}$ ($|\mathcal{J}| = 1 < 2 = |\Phi|$), sample size $M = 2$, $\alpha = 1 / 2$, $\delta = 1 / 4$, and a four-point distribution with `miscoverageRisk = 17 / 32 > 1 / 2` at both grid parameters, testing with the repaired `rcipHBPValue` under the unstopped rule `unstoppedCoarseGridSet` yields FWER success probability $638401 / 1048576 < 3 / 4 = 1 - \delta$. On the identical instance, the sequentially stopped set `gridFixedSequenceSet` satisfies $3 / 4 \le \mathbb{P}(\mathrm{FWER})$.
- **Formalization**: Retain sequential first-failure stopping along each branch seeded by $\mathcal{J}$ (`fixedSequenceSet`, `gridFixedSequenceSet`, `fwer_fixedSequenceSet`), or choose $\mathcal{J} = \Phi$ (`bonferroniSet_eq_fixedSequenceSet`).

---

### 3. Shift-Adjusted Secondary Risk Level $\alpha_k = \max(\alpha_k' - \alpha_1, 0)$ (Corollary 1, `subtex/approach.tex:299-301`)

- **Compiled source claim**: Corollary 1 (`subtex/approach.tex:299-301`) states that to calibrate a secondary risk $R_k$ ($k \ge 2$) at overall shift-inclusive target level $\alpha_k'$, it is sufficient to calibrate $R_k$ at nominal level $\alpha_k = \max(\alpha_k' - \alpha_1, 0)$, where $\alpha_1$ is the action-miscoverage level.
- **Mathematical issue**: By Eq. (25), calibrating $R_1$ at $\alpha_1$ and $R_k$ at $\alpha_k = \max(\alpha_k' - \alpha_1, 0)$ bounds the shift-inclusive union risk $R_1 + R_k$ at $\alpha_1 + \max(\alpha_k' - \alpha_1, 0) = \max(\alpha_k', \alpha_1)$ (`add_coe_shiftAdjustedLevel`). Whenever $\alpha_k' < \alpha_1$, clamping $\alpha_k$ at $0$ gives nominal target $\alpha_k = 0$, which fails for two distinct reasons:
  1. Even if a predictor trivially satisfies $R_k \le 0$ and $R_1 \le \alpha_1$, the distribution-shift union probability $\mathbb{P}(E_1 \cup E_k)$ can equal $R_1 \in (\alpha_k', \alpha_1]$.
  2. Under Hoeffding–Bentkus calibration at target $\alpha_2 = 0$, `rcipHBPValue` equals $1$ identically for every nonnegative loss and every sample size $M$ (`rcipHBPValue_zero_target_eq_one`), so calibration returns $\hat\Phi = \emptyset$ whenever $\delta < 1$.
- **Counterexample (`corollary1_fails_when_target_lt_miscoverage`)**: On `EuclideanSpace ℝ (Fin 2) × Fin 2` with $\alpha_1 = 1 / 2$, $\alpha_2' = 1 / 4$, and $\alpha_2 = \max(\alpha_2' - \alpha_1, 0) = 0$, a singleton-only softmax predictor achieves `helpRisk = 0 ≤ α₂` and `miscoverageRisk = 3 / 8 ≤ α₁`, yet the shift-inclusive union probability is $3 / 8 > 1 / 4 = \alpha_2'$, while `fixedSequenceSet` is identically empty for every $M \in \mathbb{N}$ and $\delta < 1$.
- **Formalization**: Add the admissibility condition $\alpha_1 \le \alpha_k'$ (`multiStep_shiftAdjusted_calibration`), under which $\alpha_1 + \max(\alpha_k' - \alpha_1, 0) = \alpha_k'$ (`add_coe_shiftAdjustedLevel_of_le`) attains the target shift-inclusive bound $\alpha_k'$, while unconditionally yielding $\max(\alpha_k', \alpha_1)$.

## Source & Attribution

- **Title**: *Risk-Calibrated Human-Robot Interaction via Set-Valued Intent Prediction*
- **Author(s)**: Justin Lidard, Hang Pham, Ariel Bachman, Bryan Boateng, Anirudha Majumdar
- **Copyright**: Copyright © 2024 Justin Lidard, Hang Pham, Ariel Bachman, Bryan Boateng, Anirudha Majumdar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.15959 (`arXiv:2403.15959v1`); arXiv cs.RO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**:
  - **Section III (`subtex/formulation2.tex`) & Appendix C (`subtex/appendix.tex`, lines 182–218)**: finite-horizon human-robot POMDP dynamics, Bellman value functions and optimal greedy policies (`bellmanValue_eq_ciInf_cumulativeCost`), softmax intent scoring (`intentConfidence`), action-aggregated scores (`aggregatedActionScore`), predicted action sets (`intentFilteredActionSet`, `predictedActionSet`), the sorting intent-vs-action cardinality separation (`sorting_ncard_separation`), set-valued deployment (`rcipDeploy`), and the two-scenario temperature-rescaling separation (`tempScaling_separation`). Note that Eq. (11) (`subtex/formulation2.tex:88`) writes the predicted action set with an extra intent-level filter $z \in \mathcal{S}_{\lambda, \theta}$ (`intentFilteredActionSet`), whereas `subtex/approach.tex:195` sums directly over $z \in \mathcal{Z}$ (`predictedActionSet`); both definitions are formalized and separated/related in [`Formulation.lean`](Papers/arxiv_2403_15959/Formulation.lean).
  - **Section IV-A–C (`subtex/approach.tex`, lines 25–142)**: population and empirical risks, exact finite-sample super-uniformity of the Hoeffding–Bentkus `p`-value (`rcipHBPValue`, `measureReal_rcipHBPValue_le`), fixed-sequence and coarse-grid FWER control (`fixedSequenceSet`, `gridFixedSequenceSet`, `fwer_fixedSequenceSet`, `ltt_singleRisk_fwer`, `ltt_multiRisk_fwer`, `ltt_pairRisk_fwer`), conformal nonconformity reduction (`actionNonconformityScore`, `mem_predictedActionSet_iff_nonconformityScore_le`), **Proposition 1** (`singleStep_singleRisk_control`, `singleStep_singleRisk_selector_control`, `singleStep_singleRisk_grid_control`), **Proposition 2** (`singleStep_multiRisk_control`, `singleStep_multiRisk_selector_control`), and a non-vacuous single-step multi-risk witness (`singleStep_multiRisk_witness`).
  - **Section IV-D–E (`subtex/approach.tex`, lines 177–301)**: sequence-level score minimization (`seqAggregatedScore`), causal Cartesian product equivalence (`seqPredictedActionSet_eq_causalPredictedActionSet`, `seqOptimalAction_mem_seqPredictedActionSet_iff_mem_causalPredictedActionSet`), closed-loop trajectory coupling outside step/sequence OOD events (`rcipRollout_eq_nominalRollout_of_notMem_stepOODEvent`, `notMem_stepOODEvent_iff_forall_rcipRolloutDeployments_eq_some`), **Proposition 3** (`multiStep_singleRisk_control`, `multiStep_singleRisk_rollout_control`), **Proposition 4** (`measureReal_union_le_of_populationRisk_indicator_le`, `multiStep_multiRisk_ood_control`, `multiStep_multiRisk_rollout_control`), **Corollary 1** (`shiftAdjustedLevel`, `multiStep_shiftAdjusted_calibration`), and a closed-loop multi-step multi-risk witness (`multiStep_multiRisk_witness`).
  - **Formalization notes**: Three literal statement discrepancies in `subtex/approach.tex` (`max` vs. `min` in Eq. (15), unstopped coarse-grid rejection in Eq. (17), and missing $\alpha_1 \le \alpha_k'$ admissibility in Corollary 1) are accompanied by compiling counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2403_15959/ErrataCounterexamples.lean) and detailed in `## Formalization Notes`.
- **Non-theorem experimental sections**: Simulation and hardware experiments, PPO/Transformer training pipelines, and GPT-4V evaluations (`subtex/experiments.tex`, `subtex/appendix.tex` lines 3–180 and 220–273) are experimental evaluations outside the mathematical proof scope.

## Module Map

| Module | Contents | Source Anchor |
|:--- |:--- |:--- |
| [`Papers/arxiv_2403_15959.lean`](Papers/arxiv_2403_15959/) | Top-level umbrella export | `main.tex` |
| [`Papers/arxiv_2403_15959/Formulation.lean`](Papers/arxiv_2403_15959/Formulation.lean) | POMDP dynamics, Bellman optimality, softmax & action sets, RCIP deployment, Appendix C separation | `subtex/formulation2.tex`, `subtex/appendix.tex:182-218` |
| [`Papers/arxiv_2403_15959/SingleStep.lean`](Papers/arxiv_2403_15959/SingleStep.lean) | LTT FWER control, Hoeffding–Bentkus calibration, conformal reduction, Propositions 1–2 | `subtex/approach.tex:25-142` |
| [`Papers/arxiv_2403_15959/MultiStep.lean`](Papers/arxiv_2403_15959/MultiStep.lean) | Sequence-level/causal equivalence, closed-loop rollout coupling, Propositions 3–4, Corollary 1 | `subtex/approach.tex:177-301` |
| [`Papers/arxiv_2403_15959/ErrataCounterexamples.lean`](Papers/arxiv_2403_15959/ErrataCounterexamples.lean) | Genuine-carrier counterexamples for Eq. (15), Eq. (17), Corollary 1 | `subtex/approach.tex:68, 84, 299-301` |
| [`PaperLib/Probability/Concentration/HoeffdingConvex.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Concentration/HoeffdingConvex.lean) | Reusable Hoeffding convex Bernoulli comparison for independent `[0, 1]` sums | Reusable probability library |
| [`PaperLib/Probability/Concentration/Bentkus.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Concentration/Bentkus.lean) | Reusable Bentkus `e`-binomial tails and super-uniform Hoeffding–Bentkus `p`-values | Reusable probability library |
