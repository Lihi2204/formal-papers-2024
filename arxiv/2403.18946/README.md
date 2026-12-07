# Random Aggregate Beamforming for Over-the-Air Federated Learning in Large-Scale Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical formulations, channel distributions, large-scale asymptotic theorems, and multi-randomization convergence analyses from `arXiv:2403.18946v1` (`Random_TCOM.tex`).

## Formalization Notes

All citations refer to the compiled LaTeX source `Random_TCOM.tex` of Chunmei Xu, Shengheng Liu, Yongming Huang, Bjorn Ottersten, and Dusit Niyato, *"Random Aggregate Beamforming for Over-the-Air Federated Learning in Large-Scale Networks"* (`arXiv:2403.18946v1`).

### Theorem 4 (Section V.B, lines 841–893)

The verbatim statement of Theorem 4 (`Random_TCOM.tex`, lines 875–884) asserts that for $\bar{\Lambda} = \min(\Lambda_1, \dots, \Lambda_{N_m})$ and any $\Xi \in \mathbb{N}$,
$$\lim_{N_m \to \infty} \mathbb{P}(\bar{\Lambda} > \gamma^* - \Xi) = 1,$$
and its proof (lines 885–893) writes $\mathbb{P}(\bar{\Lambda} > \gamma^* - \Xi) = 1 - (1 - J(\Xi; \gamma^*))^{N_m}$, where $J(\Xi; \gamma^*) = \mathbb{P}(\Lambda = \gamma^* - \Xi)$ was defined in Eq. (33) (lines 851–857) as a PMF. Under the paper's standing assumptions, this statement exhibits four mathematical discrepancies, three of which are demonstrated by compiling counterexamples in `Papers/arxiv-2403.18946/RefinedBeamforming.lean`:

1. **Minimum instead of maximum over $N_m$ randomizations (line 876)**:
   Algorithm 2 (lines 718–735) keeps the candidate vector $\mathbf{m}_r$ achieving the *maximum* selected device count $\max_{1 \le i \le N_m} \Lambda_i$. By contrast, Theorem 4 defines $\bar{\Lambda} = \min(\Lambda_1, \dots, \Lambda_{N_m})$. When $\mathbb{P}(\Lambda > \gamma^* - \Xi) < 1$, we instead have $\mathbb{P}(\min_i \Lambda_i > \gamma^* - \Xi) = \mathbb{P}(\Lambda > \gamma^* - \Xi)^{N_m} \to 0$ as $N_m \to \infty$.
   - **Formal counterexample**: `Papers.arxiv_2403_18946.counterexample_min_of_thm_random_ana_1` (`N = 2`, `K = 2`, $\mathbf{h}_0 = (2, 0)$, $\mathbf{h}_1 = (0, 2)$, $P = \sigma^2 = \overline{\mathrm{MSE}} = 1$, $\gamma^* = 2$, $\Xi = 1$) proves $\gamma^* = 2$, $\mathbb{P}(\Lambda > 1) < 1$, and $\mathbb{P}(\min_i \Lambda_i > 1) = \mathbb{P}(\Lambda > 1)^{N_m} \to 0 \ne 1$.

2. **Zero gap parameter $\Xi = 0 \in \mathbb{N}$ (lines 854, 879, 882)**:
   Because every unit-norm vector satisfies $\Lambda_i \le \gamma^*$, neither the minimum nor the maximum over $N_m \ge 1$ draws can strictly exceed $\gamma^* - 0 = \gamma^*$. Thus $\mathbb{P}(\bar{\Lambda} > \gamma^* - 0) = 0$ identically.
   - **Formal counterexample**: `Papers.arxiv_2403_18946.counterexample_xi_zero_of_thm_random_ana_1` proves that for arbitrary channels, parameters, and `N_m ≥ 1`, both $\bar{\Lambda}_{\max}$ and $\bar{\Lambda}_{\min}$ satisfy $\mathbb{P}(\bar{\Lambda} > \gamma^* - 0) = 0$.

3. **Boundary realizations at $\Xi = 1$ with equality-only optima (line 882)**:
   Even after replacing $\min$ by $\max$ and restricting to $\Xi \ge 1$, the strict threshold $\bar{\Lambda}_{\max} > \gamma^* - 1$ (equivalently $\bar{\Lambda}_{\max} = \gamma^*$) can still have probability zero when optimal beamforming vectors attain the threshold $\mathrm{MSE}_k \le \overline{\mathrm{MSE}}$ only with equality on a measure-zero subset of the unit sphere.
   - **Formal counterexample**: `Papers.arxiv_2403_18946.counterexample_boundary_xi_one_of_thm_random_ana_1` (`N = 2`, `K = 2`, $\mathbf{h}_0 = (\sqrt{2}, 0)$, $\mathbf{h}_1 = (0, \sqrt{2})$, $P = \sigma^2 = \overline{\mathrm{MSE}} = 1$) proves $\gamma^* = 2$ (witnessed by $\mathbf{m}^* = (1/\sqrt{2}, 1/\sqrt{2})$), $\Lambda(\mathbf{m}) > 1 \iff |m_0|^2 = 1/2$, uniform sphere measure `0` for $\{|m_0|^2 = 1/2\}$, and hence $\mathbb{P}(\max_i \Lambda_i > \gamma^* - 1) = 0$ for every $N_m \ge 1$.

4. **PMF vs. survival probability in the proof (lines 851–857, 888)**:
   Equation (33) defines $\beta = J(\Xi; \gamma^*) = \mathbb{P}(\Lambda = \gamma^* - \Xi)$ as a probability mass function (which is generally non-monotone in $\Xi$), yet lines 856–857 assert that $J(\Xi; \gamma^*)$ is monotonically nondecreasing in $\Xi$ and line 888 writes $\mathbb{P}(\bar{\Lambda} > \gamma^* - \Xi) = 1 - (1 - J(\Xi; \gamma^*))^{N_m}$. The intended monotone quantity is the upper-tail survival probability $J_{>}(\Xi; \gamma^*) = \mathbb{P}(\Lambda > \gamma^* - \Xi)$.

#### Formal Repair

In `Papers/arxiv-2403.18946/RefinedBeamforming.lean`, Theorem 4 is formalized in amended form (`device_multiRandom_prob_eq`, `device_multiRandom_prob_nat_eq`, `tendsto_device_multiRandom`, `device_multiRandom_log_bound`) by:
1. Using the running maximum `barLambdaMax` (matching `refinedSelectedCount` / Algorithm 2);
2. Replacing the PMF $J(\Xi; \gamma^*)$ with the monotone upper-tail probability `deviceSuboptProb` ($J_{>}(\Xi; \gamma^*) = \mathbb{P}(\Lambda > \gamma^* - \Xi)$); and
3. Requiring positive tail mass $0 < J_{>}(\Xi; \gamma^*)$, which holds unconditionally when $\Xi > \gamma^*$ (`deviceSuboptProb_eq_one_of_gt`) and under strict interior feasibility $\exists \mathbf{m}_0 \in \mathcal{M},\ \Lambda_{\mathrm{strict}}(\mathbf{m}_0) > \gamma^* - \Xi$ (`deviceSuboptProb_pos_of_strict`), e.g. for $\Xi \ge 1$ whenever some optimal beamformer satisfies $\mathrm{MSE}_k(\mathbf{m}^*) < \overline{\mathrm{MSE}}$ strictly on at least $\gamma^* - \Xi + 1$ selected devices.

## Source & Attribution

- **Title**: *Random Aggregate Beamforming for Over-the-Air Federated Learning in Large-Scale Networks*
- **Author(s)**: Chunmei Xu, Shengheng Liu, Yongming Huang, Bjorn Ottersten, Dusit Niyato
- **Copyright**: Copyright © 2024 Chunmei Xu, Shengheng Liu, Yongming Huang, Bjorn Ottersten, Dusit Niyato (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.18946 (`arXiv:2403.18946v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope (Sections II–V of `arXiv:2403.18946v1`)**:
  - **Section II (`SystemModel.lean`)**: Federated learning local updates and global aggregation, over-the-air computation (`AirComp`) fading-plus-noise MSE decomposition, complex white Gaussian noise covariance bridge (`ChannelDistribution.lean`), and zero-fading MSE.
  - **Section III (`SystemModel.lean`)**: Joint device-selection and aggregate-beamforming MSE minimization problem (`eq:SIMO`) with optimal closed-form precoder and scaling factor elimination (`eq:SIMO1`, `eq:SIMO1_1`), and per-device MSE threshold device-count maximization (`eq:SIMO3`).
  - **Section IV (`SystemModel.lean`, `ChannelDistribution.lean`, `AsymptoticMse.lean`, `DeviceSelectionAsymptotics.lean`)**:
    - Phase-invariance lemma (`thm:infinity-1`) and uncountably/infinitely many optimal beamforming solutions (`thm:infinity`).
    - Uniform complex unit-sphere sampling via normalized complex Gaussian vectors, Rayleigh modulus `Z_k`, exponential power `Z_k^2`, and inverse weighted gain `Y_k` (`eq:CDF`, `eq:CDF1`, `eq:pdf1`, quantile formula).
    - Exact CDF of the `S`-th order statistic `Y_{S:K}` (`eq:CDF2`), asymptotic mean and variance (`eq:appro_mu`, `eq:appro_var`), central order-statistic asymptotic normality (`thm:infinity_K`, proved via `ProbabilityTheory.tendstoInDistribution_central_orderStatistic_oneBased`), and Theorem 1 (`thm:optimal`: finite expectation for `K ≥ S + 1` and vanishing expected MSE `E[X_K] → 0`, `E[X_K*] → 0` as `K → ∞`).
    - Binomial law and exact PMF of the selected device count `Λ` (`eq:PFM`), exact expectation and variance, De Moivre–Laplace CLT and asymptotic symmetry, delta-method convergence of the normalized `[Λ_min, Λ_max]` concentration interval to `Φ(3) - Φ(-3)`, and Case 1 / Case 2 threshold-shift monotonicity (Theorem 2, `thm:MSE_thre`).
  - **Section V (`RefinedBeamforming.lean`)**: Multi-randomization algorithms (Algorithms 1 & 2, noting that Algorithm 1's loop state tracks the running best gain and Algorithm 2 maximizes device count despite "Minimization" in the source caption), Theorem 3 (`thm:random_ana`) multi-randomization MSE convergence, Amended Theorem 4 (`thm:random_ana-1`) with formal counterexamples to the verbatim printed statement (see `## Formalization Notes`), Section V.C monotonicity observations, and explicit joint non-vacuity witnesses.
- **Outside mathematical-theorem scope**: Section VI (`Simulation`, lines 919–1258) reports numerical Monte Carlo experiments, benchmark comparisons (`DC`, `ℓ_1 + SDR`), and neural-network training curves (`MNIST10`, `CIFAR10`), which contain no mathematical theorems.

## Module Map

- `Papers/arxiv-2403.18946.lean`: Top-level umbrella export (`Papers.arxiv_2403_18946`).
- `Papers/arxiv-2403.18946/SystemModel.lean`: FL/AirComp system model, problem reformulations, phase invariance, and fixed-beamformer selection.
- `Papers/arxiv-2403.18946/ChannelDistribution.lean`: Complex-to-real Euclidean bridge, white noise covariance, uniform complex-sphere measure, Rayleigh and inverse-gain laws.
- `Papers/arxiv-2403.18946/AsymptoticMse.lean`: Order-statistic MSE CDF, central order-statistic CLT (`thm:infinity_K`), and asymptotic optimality (`thm:optimal`).
- `Papers/arxiv-2403.18946/DeviceSelectionAsymptotics.lean`: Binomial PMF (`eq:PFM`), De Moivre–Laplace CLT, `[Λ_min, Λ_max]` concentration, and threshold shifts (`thm:MSE_thre`).
- `Papers/arxiv-2403.18946/RefinedBeamforming.lean`: Multi-randomization algorithms, Theorems 3–4 (with amended Theorem 4 and three formal counterexamples), Section V.C observations, and joint non-vacuity witnesses.
- `## Formalization Notes`: Statement discrepancies in `arXiv:2403.18946v1` and their formal counterexamples and repairs.
- Supporting library module: `PaperLib/Probability/ExtremeValue/OrderStatisticSpacing/Central.lean` (David–Nagaraja central order-statistic asymptotic normality, Theorem 8.5.1, proved under standard Lean axioms).
