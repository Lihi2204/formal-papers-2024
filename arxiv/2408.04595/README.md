# Inference with the Upper Confidence Bound Algorithm (`arXiv:2408.04595v1`)

Lean 4 formalization of Koulik Khamaru and Cun-Hui Zhang, *Inference with the Upper Confidence Bound Algorithm* (`arXiv:2408.04595v1`).

## Formalization Notes

### 1. Confidence-Interval Half-Width Formula in Eq. `(3.4)`

- **Source location**: `arXiv:2408.04595v1`, Section 3.3 (*Statistical inference*), Eq. `(3.4)` and Theorem 3.2.
- **Note**: Eq. `(3.4)` defines the $1 - \alpha$ confidence interval for a linear contrast $u^\top \mu$ as
  $$\mathcal{C}_{u, \alpha} = \left[ u^\top \bar{X}_T - z_{1 - \alpha/2} \cdot \sum_{a = 1}^K \frac{\hat{\sigma}_a u_a^2}{n_{a, T}}, \qquad u^\top \bar{X}_T + z_{1 - \alpha/2} \cdot \sum_{a = 1}^K \frac{\hat{\sigma}_a u_a^2}{n_{a, T}} \right].$$
  Under Theorem 3.1 and the joint asymptotic normality of $(\sqrt{n_{a, T}}(\bar{X}_{a, T} - \mu_a))_{a \in [K]}$ with covariance $\operatorname{diag}(\sigma_1^2, \ldots, \sigma_K^2)$ (Section 5.2, Eq. `(5.19)`, which prints $1 / \sqrt{n_{a, T}}$ in place of $\sqrt{n_{a, T}}$), the asymptotic variance of $u^\top \bar{X}_T$ is $\sum_{a=1}^K \sigma_a^2 u_a^2 / n_{a, T}$, so the standard error is
  $$\widehat{\mathrm{se}}_u = \sqrt{\sum_{a = 1}^K \frac{\hat{\sigma}_a^2 u_a^2}{n_{a, T}}}.$$
  Because Eq. `(3.4)` omits the outer square root and writes $\hat{\sigma}_a$ instead of $\hat{\sigma}_a^2$, its half-width $z_{1 - \alpha/2} \sum_{a=1}^K \hat{\sigma}_a u_a^2 / n_{a, T}$ is of order $O(1 / n_{a, T}) = o(1 / \sqrt{n_{a, T}})$ whenever $u \neq 0$ and $\sigma_a > 0$, so the coverage probability converges to $0$ as $T \to \infty$ rather than $1 - \alpha = \Phi(z_{1-\alpha/2}) - \Phi(-z_{1-\alpha/2})$.
- **Formalized counterexample**:
  - `litConfInterval` (`Papers/arxiv_2408_04595/Defs.lean`) defines the literal interval from Eq. `(3.4)`.
  - `litConfInterval_coverage_tendsto_zero` and `gaussBandit_twoArm_litConfInterval_coverage_tendsto_zero` (`Papers/arxiv_2408_04595/Examples.lean`) prove that on a canonical $2$-armed Gaussian UCB bandit (`gaussBanditMeasure twoArmMeans` with $\mu = (1, 0)$ and $\sigma_0^2 = \sigma_1^2 = 1$), for $u = (1, 1)$ and every $z > 0$,
    $$\lim_{T \to \infty} \mathbb{P}\!\left(u^\top \mu \in \text{litConfInterval}(\ldots, z, T)\right) = 0.$$
- **Amended formalization and hypotheses**:
  - `confInterval` (`Papers/arxiv_2408_04595/Defs.lean`) uses the standard-error half-width $z \sqrt{\sum_{a=1}^K \hat{\sigma}_a^2 u_a^2 / n_{a, T}}$.
  - `ucb_confidence_interval_coverage` (`Papers/arxiv_2408_04595/ConfidenceIntervals.lean`) and its concrete instantiation `gaussBandit_twoArm_confInterval_coverage` (`Papers/arxiv_2408_04595/Examples.lean`) prove that $\lim_{T \to \infty} \mathbb{P}(u^\top \mu \in \text{confInterval}(\ldots, z, T)) = \Phi(z) - \Phi(-z)$ for every $z \ge 0$ and every direction $u$ with $\sum_{a=1}^K \sigma_a^2 u_a^2 > 0$, under the additional standard measurability hypotheses on `A, X` and non-degeneracy hypothesis `hσ_pos : ∀ a, 0 < σSq a` (all arms have strictly positive variance).

## Source & Attribution

- **Title**: *Inference with the Upper Confidence Bound Algorithm*
- **Author(s)**: Koulik Khamaru, Cun-Hui Zhang
- **Copyright**: Copyright © 2024 Koulik Khamaru, Cun-Hui Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.04595 (`arXiv:2408.04595v1`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All definitions, structural propositions, and main theorems from Sections 2–5 of `arXiv:2408.04595v1` (`aos-UCB.tex`) are formalized:
  - Fixed-$K$ arm-pull stability (**Theorem 3.1**, `bandit_stability`);
  - Joint and marginal asymptotic normality of sample arm means (`arm_unstudentized_asymptotic_normality`, `arm_asymptotic_normality`, `joint_arm_asymptotic_normality`);
  - Consistent empirical variance estimation (**Corollary 1**, `bandit_sampleVar_tendstoInMeasure`);
  - Asymptotically exact confidence intervals for linear contrasts $u^\top \mu$ (**Theorem 3.2**, `ucb_confidence_interval_coverage`, using the standard-error half-width $z \sqrt{\sum_a \hat{\sigma}_a^2 u_a^2 / n_{a,T}}$; see `## Formalization Notes` regarding the literal half-width printed in Eq. `(3.4)`);
  - Growing-arm stability when $K = K(T) \to \infty$ with $\log K(T) / \log T \to 0$ (**Theorem 4.1**, `growing_arms_bandit_stability`).
- **Omitted items**: Numerical simulation figures in Sections 1 and 3.1 are empirical plots and are not formalized.

## Module Map

| Paper Section | Module | Key Declarations |
| --- | --- | --- |
| Sec. 2 & Sec. 3.1 (Bandit setup, UCB, characteristic equation) | [`Defs.lean`](Papers/arxiv_2408_04595/Defs.lean) | `pullCount`, `sampleMean`, `sampleVar`, `regret`, `ucbIndex`, `IsUCBAllocation`, `ucbPolicyArms`, `IsSubgaussianBanditEnv`, `IsArmStable`, `charEq`, `nStarOpt`, `armTargetPulls`, `confInterval`, `litConfInterval` |
| Sec. 5.1.1 (LIL concentration) | [`Concentration.lean`](Papers/arxiv_2408_04595/Concentration.lean) | `lil_concentration_one_sided`, `lil_concentration`, `measureReal_compl_goodEvent_le`, `measureReal_goodEvent_ge` |
| Sec. 5.1.2 (Deterministic UCB arm bounds) | [`UCBBounds.lean`](Papers/arxiv_2408_04595/UCBBounds.lean) | `armPull_upper_bound`, `armPull_lower_bound`, `optimal_arm_pull_ge_div_two_K`, `armPull_sandwich` |
| Sec. 3.1 & Sec. 5.1 (Characteristic root analysis) | [`RootStability.lean`](Papers/arxiv_2408_04595/RootStability.lean) | `existsUnique_nStarOpt`, `charEq_nStarOpt`, `inv_K_le_nStarOpt_div_T`, `nStarOpt_div_T_le_one`, `ratio_sub_one_le_of_charEq_close`, `armTargetPulls_ratio_sub_one_le`, `tendsto_armTargetPulls_atTop` |
| Sec. 3.2 (**Theorem 3.1**: UCB arm-pull stability) | [`Stability.lean`](Papers/arxiv_2408_04595/Stability.lean) | `armPull_ge_of_goodEvent`, `charEq_pullCount_close_of_goodEvent`, `armPull_ratio_sub_one_le_on_goodEvent`, `bandit_stability` |
| Sec. 4 (**Theorem 4.1**: Growing number of arms) | [`GrowingArms.lean`](Papers/arxiv_2408_04595/GrowingArms.lean) | `tendsto_natCast_div_self_of_tendsto_log_div_log`, `nearOptimalArms_density_ge_inv_K`, `growing_arms_bandit_stability` |
| Sec. 3.3 & Sec. 5.2 (Asymptotic normality & **Corollary 1**) | [`Inference.lean`](Papers/arxiv_2408_04595/Inference.lean) | `sampleMean_tendstoInMeasure_of_isArmStable`, `sampleVar_tendstoInMeasure_of_isArmStable`, `bandit_sampleVar_tendstoInMeasure`, `arm_unstudentized_asymptotic_normality`, `arm_asymptotic_normality`, `joint_arm_asymptotic_normality` |
| Sec. 3.3 & Sec. 5.2 (**Theorem 3.2**: Confidence intervals) | [`ConfidenceIntervals.lean`](Papers/arxiv_2408_04595/ConfidenceIntervals.lean) | `ucb_confidence_interval_coverage` |
| Concrete Gaussian witness & Eq. `(3.4)` counterexample | [`Examples.lean`](Papers/arxiv_2408_04595/Examples.lean) | `gaussBanditMeasure`, `gaussUCBArms`, `gaussBandit_twoArm_stability`, `gaussBandit_twoArm_confInterval_coverage`, `litConfInterval_coverage_tendsto_zero`, `gaussBandit_twoArm_litConfInterval_coverage_tendsto_zero` |
