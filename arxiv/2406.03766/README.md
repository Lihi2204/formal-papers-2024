# Privacy Preserving Semi-Decentralized Mean Estimation over Intermittently-Connected Networks (`arXiv:2406.03766v1`)

Lean 4 formalization of the system model, MSE decomposition and upper bounds, local and central
differential privacy guarantees, projected gradient descent parameter optimization, and Erdős–Rényi
graph analysis for the PriCER protocol from `arXiv:2406.03766v1`. All declarations are formalized
inside `namespace Papers.arxiv_2406_03766` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2406_03766.lean`](Papers/arxiv_2406_03766/): Root umbrella importing all seven
  modules below.
- [`Papers/arxiv_2406_03766/SystemModel.lean`](Papers/arxiv_2406_03766/SystemModel.lean): Sample mean `sampleMean`,
  two-stage PriCER local/global estimators (`pricerLocalSignal`, `pricerGlobalEstimate`),
  relay aggregates (`relayAggregate`, `relayAggregateWithout`, `relaySignalWithout`), expected
  node weights `expectedNodeWeight`, topology-induced and privacy-induced variance bounds
  (`tivUpperBound`, `tivUpperBoundPaper`, `pivUpperBound`), and bias functionals (`biasL1`,
  `biasL2`) (Sections II–III and V).
- [`Papers/arxiv_2406_03766/EstimationError.lean`](Papers/arxiv_2406_03766/EstimationError.lean): Signal/noise MSE
  decomposition (`mse_eq_tiv_add_piv`, `mse_eq_tiv_add_piv_of_indep`), exact privacy-induced
  variance formula (`piv_eq_pivUpperBound`), topology-induced variance upper bound
  (`tiv_le_tivUpperBound`), worst-case MSE bound (`pricer_mse_le_tiv_add_piv`,
  `pricer_sSup_mse_le_tiv_add_piv`, Theorem 3.1 amended), and counterexample
  `tivUpperBoundPaper_counterexample` to the unsigned bias term in Equation (4) (Section III,
  Appendix A).
- [`Papers/arxiv_2406_03766/GaussianMechanismVec.lean`](Papers/arxiv_2406_03766/GaussianMechanismVec.lean): Isotropic
  $d$-dimensional Gaussian laws `gaussianIso` on `EuclideanSpace ℝ (Fin d)`, rotational invariance
  via `LinearIsometryEquiv` (`isApproxIndistinguishable_gaussianIso`, standard Gaussian mechanism,
  Appendix G), Bernoulli-gated mixture privacy (`isApproxIndistinguishable_bernoulliMix`),
  Lebesgue density (`gaussianIso_eq_withDensity`), and variance-shifted Gaussian
  indistinguishability (`measureReal_gaussianIso_varShift_le`).
- [`Papers/arxiv_2406_03766/LocalPrivacyAndBernstein.lean`](Papers/arxiv_2406_03766/LocalPrivacyAndBernstein.lean):
  Local node privacy guarantee (`isApproxIndistinguishable_localSignalLaw`, Theorem 4.1), exact
  quadratic Bernstein concentration radius `bernsteinRadius`, two-sided Bernstein tail bound
  `bernstein_tail_bound_of_iIndepFun` (Corollary 4.4 & Lemma 14.4), and counterexample
  `bernsteinRadiusPaper_quad_counterexample` (Section IV-A–B, Appendices G-A and H).
- [`Papers/arxiv_2406_03766/RelayPrivacy.lean`](Papers/arxiv_2406_03766/RelayPrivacy.lean): Subset activation product
  measures `subsetProb`, relay aggregate distributions (`relayAggregateLaw`,
  `relayAggregateWithoutLaw`), central node-identity protection at a relay
  (`measureReal_relayAggregateWithoutLaw_le_repaired`, Theorem 4.2 amended), counterexample
  `relayIdentity_paper_counterexample`, and central local-data protection at a relay
  (`isApproxIndistinguishable_relayData`, Theorem 4.3) (Section IV-B, Appendices B–C).
- [`Papers/arxiv_2406_03766/ParameterServerPrivacy.lean`](Papers/arxiv_2406_03766/ParameterServerPrivacy.lean): Relay output
  and parameter-server reception laws (`relayOutputLaw`, `psSingleLaw`, `psJointLaw`), single- and
  multi-relay central node-identity protection at the parameter server
  (`measureReal_psSingleWithoutLaw_le_repaired`, `measureReal_psJointWithoutLaw_le_repaired`,
  Theorem 4.5 amended), and multi-relay central local-data protection at the parameter server
  (`isApproxIndistinguishable_psSingle_data`, `isApproxIndistinguishable_psJoint_data`,
  Theorem 4.5) (Section IV-C, Appendix D).
- [`Papers/arxiv_2406_03766/OptimizationAndErdosRenyi.lean`](Papers/arxiv_2406_03766/OptimizationAndErdosRenyi.lean):
  Local-privacy feasibility cone `privacyCone`, closed-form Euclidean projection `coneProj`
  (Algorithm 3, Appendix E), projected gradient descent step/trajectory (`pgdStep`, `pgdRun`),
  closed-form optimal Erdős–Rényi parameters (`erdosRenyiOptAlpha`, `erdosRenyiOptGamma`,
  `erdosRenyiOptSigma`) and global optimality (`erdosRenyiOpt_global_min`), $\lambda \to \infty$
  MSE limit (`erdosRenyiLimitMSE`, `tendsto_erdosRenyiOpt_mse`, `erdosRenyiLimitMSE_le_paper`),
  non-collaborative comparison (`tendsto_erNonCollabMSE_atTop`), and Erdős–Rényi central privacy
  bounds (`erRelayIdentityEpsilonPaper`, `erRelayIdentityEpsilonRepaired_le`,
  `erRelayIdentityEpsilonRepaired_asymptotic_le`) (Section V, Appendices E–F).
- `## Formalization Notes`: Detailed formalization notes for four formulas in `arXiv:2406.03766v1`,
  together with Lean counterexamples and amended bounds.

## Scope & Verification Notes

- All mathematical definitions, lemmas, propositions, theorems, and corollaries in Sections II–V
  and Appendices A–H of `arXiv:2406.03766v1` are formalized and proven under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- Theorems 4.1–4.3 and 4.5 are formalized in the standard Dwork–Roth Gaussian-mechanism regime
  $\epsilon \le 1$ (`InformationTheory.isApproxIndistinguishable_gaussianReal`).
- Appendix F's Erdős–Rényi central node-identity privacy analysis inherits Formalization Notes 2
  and 3; both the paper's verbatim expression (`erRelayIdentityEpsilonPaper`) and the amended
  central privacy bounds (`erRelayIdentityEpsilonRepaired_le`,
  `erRelayIdentityEpsilonRepaired_asymptotic_le`) are formalized in
  `OptimizationAndErdosRenyi.lean`.
- Section VI of `arXiv:2406.03766v1` consists solely of numerical simulations on synthetic,
  CIFAR-10, and Fashion-MNIST data and contains no mathematical theorems or proofs.

## Formalization Notes

Mathematical discrepancies identified in the compiled LaTeX source of Rajarshi Saha, Mohamed Seif,
Michal Yemini, Andrea J. Goldsmith, and H. Vincent Poor, *Privacy Preserving Semi-Decentralized Mean
Estimation over Intermittently-Connected Networks* (`arXiv:2406.03766v1`), together with formal
counterexamples and amended results in `Papers/arxiv_2406_03766/`.

### 1. Missing absolute value inside the topology-induced variance bound (Section III, Theorem 3.1, Equation (4); Appendix A)

- **Compiled location**: Section III, Theorem 3.1, Equation (4), and Appendix A.
- **Statement in paper**: The topology-induced variance upper bound is written as
  $$\sigma_{\mathrm{tiv}}^2(\mathbf{p}, \mathbf{P}, \mathbf{A})
    = \frac{R^2}{n^2}\left[\sum_{i,j \in [n]} p_j p_{ij}(1 - p_{ij}) \alpha_{ij}^2
      + \sum_{i,j,l \in [n]} p_j (1 - p_j) p_{ij} p_{lj} \alpha_{ij} \alpha_{lj}
      + \sum_{i,j \in [n]} p_i p_j \bigl(E_{\{i,j\}} - p_{ij} p_{ji}\bigr) \alpha_{ij} \alpha_{ji}
      + \left(\sum_{i \in [n]} (S_i - 1)\right)^2\right],$$
  dropping the absolute values in $\left(\sum_{i \in [n]} |S_i - 1|\right)^2$ when bounding the
  cross-product term $\sum_{i, l \in [n]} (S_i - 1)(S_l - 1)\langle x_i, x_l\rangle$ via
  Cauchy–Schwarz and $\|x_i\|_2 \le R$.
- **Details**: When the signed deviations $S_i - 1$ cancel ($\sum_{i=1}^n (S_i - 1) = 0$)
  while the data vectors $x_i$ align with the signs of $S_i - 1$, the actual topology-induced
  variance exceeds the paper's expression whenever $\sum_{i=1}^n |S_i - 1| > 0$.
- **Counterexample and formalization**:
  - Counterexample: [`Papers.arxiv_2406_03766.tivUpperBoundPaper_counterexample`](Papers/arxiv_2406_03766/EstimationError.lean)
    constructs $n = 2$, $d = 1$, $R = 1$, $p = (1, 1)$, $P = E = \mathbf{1}_{2 \times 2}$,
    $A = \mathrm{diag}(2, 0)$ (giving $S_0 = 2$, $S_1 = 0$, so $(S_0 - 1) + (S_1 - 1) = 0$ while
    $|S_0 - 1| + |S_1 - 1| = 2$), $\Sigma = 0$, and $x_0 = 1$, $x_1 = -1$, where the exact
    topology-induced variance (and MSE) is $1 > 0 = \sigma_{\mathrm{tiv,paper}}^2$.
  - Adjusted formulation: [`Papers.arxiv_2406_03766.tivUpperBound`](Papers/arxiv_2406_03766/SystemModel.lean) replaces
    $(\sum_i (S_i - 1))^2$ by $(\sum_i |S_i - 1|)^2$, and
    [`Papers.arxiv_2406_03766.tiv_le_tivUpperBound`](Papers/arxiv_2406_03766/EstimationError.lean) (together with
    `pricer_mse_le_tiv_add_piv` and `pricer_sSup_mse_le_tiv_add_piv`) proves the upper bound under
    all standing hypotheses.

### 2. Factor-of-$2$ omission and $M/9$ typo in Bernstein's inequality (Section IV-B, Corollary 4.4, Equation (8); Appendix G-A, Lemma 14.4)

- **Compiled location**: Section IV-B, Corollary 4.4, Equation (8), and Appendix G-A, Lemma 14.4.
- **Statement in paper**: Lemma 14.4 writes Bernstein's tail bound for zero-mean independent
  variables $|X_k| \le M$ with variance sum $V = \sum_k \mathbb{E}[X_k^2]$ as
  $$\Pr\!\left(\sum_{k=1}^n X_k > r\right)
    \le \exp\!\left(-\frac{r^2}{V + \frac{Mr}{3}}\right)$$
  (and correspondingly $2\exp\!\left(-\frac{r^2}{V + Mr/3}\right)$ in the two-sided application),
  omitting the standard factor of $2$ in the denominator $2(V + Mr/3)$. Equation (8) then states
  the threshold radius as
  $$r = \frac{M/3 + \sqrt{M/9 + 4V / \log(2/\delta')}}{2 / \log(2/\delta')}$$
  (writing $M/9$ instead of $M^2/9$ inside the square root in addition to inheriting the omitted
  factor of $2$).
- **Details**: For $n = 1$ with a symmetric Rademacher variable $X_1 \in \{-1, +1\}$
  ($M = 1$, $V = 1$) and $r = 1/2$, $\Pr(|X_1| > 1/2) = 1$, whereas
  $2\exp(-(1/2)^2 / (1 + 1/6)) = 2 e^{-3/14} < 1$, and solving $r^2 / (2(V + Mr/3)) = \log(2/\delta')$
  requires $M^2/9$ and $2V$ under the square root.
- **Counterexample and formalization**:
  - Counterexample: [`Papers.arxiv_2406_03766.bernsteinRadiusPaper_quad_counterexample`](Papers/arxiv_2406_03766/LocalPrivacyAndBernstein.lean)
    verifies that at $M = 9$, $V = 0$, $\delta' = 2 e^{-1}$, the paper's radius
    $r_{\mathrm{paper}} = 2$ (versus $r_{\mathrm{repaired}} = 6$) fails the Bernstein quadratic
    tail equation: $2\exp(-r_{\mathrm{paper}}^2 / (2(V + M r_{\mathrm{paper}}/3))) = 2 e^{-1/3} > \delta'$.
  - Adjusted formulation: [`Papers.arxiv_2406_03766.bernsteinRadius`](Papers/arxiv_2406_03766/LocalPrivacyAndBernstein.lean)
    defines the exact quadratic root
    $r = \frac{M/3 + \sqrt{M^2/9 + 2V/\log(2/\delta')}}{1/\log(2/\delta')}$,
    and [`Papers.arxiv_2406_03766.bernstein_tail_bound_of_iIndepFun`](Papers/arxiv_2406_03766/LocalPrivacyAndBernstein.lean)
    proves $\Pr(|\sum_{k \ne j} (\tau_{kj} - p_{kj})\sigma_{kj}^2| \ge r) \le \delta'$.

### 3. Omitted variance-shift logarithmic term, inequality direction, and relay restriction in central node-identity privacy (Section IV-B, Theorem 4.2, Equations (9)–(10); Section IV-C, Theorem 4.5, Equation (13); Appendices B, D, and F)

- **Compiled location**: Section IV-B, Theorem 4.2 (Equations (9)–(10)); Section IV-C, Theorem 4.5
  (Equation (13)); Appendix B (proof of Theorem 4.2); Appendix D (proof of Theorem 4.5); and
  Appendix F (central privacy guarantee for Erdős–Rényi topologies).
- **Statement in paper**: When node $i$ is removed from relay $j$'s aggregate
  $\underline{\tilde{x}}_j = \sum_{k \ne j} \tau_{kj}(\alpha_{kj} x_k + n_{kj})$, Theorem 4.2
  states that
  $$\Pr\bigl(\underline{\tilde{x}}_j^{(-i)} \in \mathcal{S}\bigr)
    \le e^{\epsilon_{ij}^{(p)}} \Pr\bigl(\underline{\tilde{x}}_j \in \mathcal{S}\bigr)
      + p_{ij}(\delta_j^{(p)} + \delta')$$
  with
  $$\epsilon_{ij}^{(p)} = \sqrt{2\log(1.25/\delta_j^{(p)})}\,\frac{\alpha_{ij} R}{\sqrt{\zeta_j^\circ - r}},$$
  applying the equal-variance Gaussian mechanism bound even though removing node $i$ also reduces
  the Gaussian noise variance from $\sum_{k \in S} \sigma_{kj}^2$ to
  $\sum_{k \in S \setminus \{i\}} \sigma_{kj}^2 = \left(\sum_{k \in S} \sigma_{kj}^2\right) - \sigma_{ij}^2$
  whenever $\sigma_{ij} > 0$ (and likewise in Theorem 4.5 at the parameter server and in
  Appendix F for Erdős–Rényi graphs, which also inherits Note 2 in its Bernstein radius).
- **Additional structural alignments in Theorems 4.2 and 4.5**:
  - *Conditional concentration slack (Appendix B)*: Appendix B bounds
    $\Pr(\mathcal{E}^c \mid i \in \mathcal{R}_j)$ using the unconditional bound
    $\Pr(\mathcal{E}^c) \le \delta'$; `RelayPrivacy.lean` models this explicitly via a conditional
    bad-event mass bound `δ_bad`.
  - *Inequality direction in Theorem 4.5 (Equation (13) vs. Appendix D)*: Equation (13) writes
    $\Pr(\{y_j\}_{j \in [n]} \in \mathcal{S}^n) \le e^{\tilde{\epsilon}_p} \Pr(\{y_j^{(-i)}\}_{j \in [n]} \in \mathcal{S}^n) + \tilde{\delta}_p$,
    reversing the two sides relative to Theorem 4.2 (Equation (10)) and Appendix D's own proof,
    which establishes $\Pr(y_j^{(-i)} \in \mathcal{S}) \le \exp(\tilde{\epsilon}_{ij}^{(p)}) \Pr(y_j \in \mathcal{S}) + p_j \delta$
    and composes across relays. The formalization (`measureReal_psSingleWithoutLaw_le_repaired`
    and `measureReal_psJointWithoutLaw_le_repaired`) aligns with Appendix D's direction
    (`Without ≤ exp(ε) · With + δ`).
  - *Relay set restriction $i \notin J$ in Theorem 4.5*: Theorem 4.5 states its composition over
    all relays $j \in [n]$ with $p_{ij} > 0$, whereas Appendix D's reduction invokes Theorem 4.2
    for neighbor $i \ne j$ and adds relay $j$'s self-noise $\sigma_{jj}^2$ (removing node $i$ from
    its own relay output $\tilde{x}_i = \underline{\tilde{x}}_i + \alpha_{ii} x_i + n_{ii}$ is
    structurally distinct). Accordingly, `measureReal_psJointWithoutLaw_le_repaired` and
    `isApproxIndistinguishable_psJoint_data` compose over any finite relay subset
    $J \subseteq [n] \setminus \{i\}$ with $p_{ij} > 0$.
- **Details**: When $\alpha_{ij} = 0$ and $\sigma_{ij} > 0$, the literal formula gives
  $\epsilon_{ij}^{(p)} = 0$, whereas comparing $\mathcal{N}(0, \sigma_1^2 I_d)$ against
  $\mathcal{N}(0, (\sigma_1^2 + \sigma_{ij}^2) I_d)$ as $\sigma_1 \to 0^+$ concentrates all mass of
  $\underline{\tilde{x}}_j^{(-i)}$ at $\{0\}$ while $\underline{\tilde{x}}_j$ has zero mass at
  $\{0\}$, violating Equation (10).
- **Counterexample and formalization**:
  - Counterexample: [`Papers.arxiv_2406_03766.relayIdentity_paper_counterexample`](Papers/arxiv_2406_03766/RelayPrivacy.lean)
    constructs $n = 2$, $d = 1$, $p_{0,1} = 1$, $\alpha_{0,1} = 0$, $\sigma_{0,1} = 1$, $r = 1/2$,
    $\delta' = 1/4$, $\delta_p = 1/4$, where $\epsilon_{0,1}^{(p)} = 0$ while on $E = \{0\}$,
    $\Pr(\underline{\tilde{x}}_1^{(-0)} \in E) = 1 > e^0 \cdot 0 + 1 \cdot (1/4 + 1/4) = 1/2$.
  - Adjusted formulation: [`Papers.arxiv_2406_03766.relayIdentityEpsilonRepaired`](Papers/arxiv_2406_03766/RelayPrivacy.lean) and
    [`Papers.arxiv_2406_03766.psIdentityEpsilonRepaired`](Papers/arxiv_2406_03766/ParameterServerPrivacy.lean) add the
    exact variance-inflation term
    $\frac{d}{2}\log\!\left(\frac{\zeta_j^\circ - r}{\zeta_j^\circ - r - \sigma_{ij}^2}\right)$
    (and $\frac{d}{2}\log\!\left(\frac{\zeta_j^\circ + \sigma_{jj}^2 - r_j}{\zeta_j^\circ + \sigma_{jj}^2 - r_j - \sigma_{ij}^2}\right)$
    at the parameter server), which vanishes when $\sigma_{ij} = 0$, and
    [`Papers.arxiv_2406_03766.measureReal_relayAggregateWithoutLaw_le_repaired`](Papers/arxiv_2406_03766/RelayPrivacy.lean)
    and [`Papers.arxiv_2406_03766.measureReal_psJointWithoutLaw_le_repaired`](Papers/arxiv_2406_03766/ParameterServerPrivacy.lean)
    prove the amended one-sided central privacy guarantees. Appendix F's verbatim parameter is
    preserved as
    [`Papers.arxiv_2406_03766.erRelayIdentityEpsilonPaper`](Papers/arxiv_2406_03766/OptimizationAndErdosRenyi.lean) and
    amended in
    [`Papers.arxiv_2406_03766.erRelayIdentityEpsilonRepaired_le`](Papers/arxiv_2406_03766/OptimizationAndErdosRenyi.lean)
    and
    [`Papers.arxiv_2406_03766.erRelayIdentityEpsilonRepaired_asymptotic_le`](Papers/arxiv_2406_03766/OptimizationAndErdosRenyi.lean).

### 4. Missing $m^{-1}$ factor in the $\lambda \to \infty$ Erdős–Rényi optimal MSE (Section V-B, Equation (18))

- **Compiled location**: Section V-B, Equation (18), and Appendix F.
- **Statement in paper**: In the unbiased limit $\lambda \to \infty$ where
  $\alpha_* = (m p q)^{-1}$ and $\gamma_* = q^{-1}$ (with $m = |\mathcal{M}|$ relays), Equation (18)
  states the optimal MSE upper bound as
  $$\mathrm{MSE}_* = R^2\left[\frac{n - m}{n^2 p q}\left(\frac{1 - p}{m} + \frac{\xi^2 d}{\epsilon^2}\right) + \frac{1 - q}{m q}\right],$$
  omitting the $1/m$ factor on the privacy-variance term $\frac{\xi^2 d}{m \epsilon^2}$.
- **Details**: Substituting $(\alpha_*, \gamma_*, \sigma_*) = \bigl((m p q)^{-1}, q^{-1}, \frac{\xi R}{m p q \epsilon}\bigr)$
  into `tivUpperBound + pivUpperBound` yields
  $$R^2\left[\frac{n - m}{n^2 p q}\left(\frac{1 - p}{m} + \frac{\xi^2 d}{m \epsilon^2}\right) + \frac{1 - q}{m q}\right],$$
  which is strictly smaller than Equation (18) whenever $m \ge 2$, $m < n$, and $R, \xi, d > 0$.
- **Lean proof & amendment**:
  - [`Papers.arxiv_2406_03766.erdosRenyiLimitMSE`](Papers/arxiv_2406_03766/OptimizationAndErdosRenyi.lean) defines the
    exact $\lambda \to \infty$ limit with $\frac{\xi^2 d}{m \epsilon^2}$,
    [`Papers.arxiv_2406_03766.tendsto_erdosRenyiOpt_mse`](Papers/arxiv_2406_03766/OptimizationAndErdosRenyi.lean)
    proves convergence of the finite-$\lambda$ MSE upper bound to `erdosRenyiLimitMSE` as
    $\lambda \to \infty$, and
    [`Papers.arxiv_2406_03766.erdosRenyiLimitMSE_le_paper`](Papers/arxiv_2406_03766/OptimizationAndErdosRenyi.lean)
    proves `erdosRenyiLimitMSE ≤ erdosRenyiLimitMSEPaper`.

## Source & Attribution

- **Title**: Privacy Preserving Semi-Decentralized Mean Estimation over Intermittently-Connected
  Networks
- **Authors**: Rajarshi Saha, Mohamed Seif, Michal Yemini, Andrea J. Goldsmith, H. Vincent Poor
- **Source**: `arXiv:2406.03766v1` (<https://arxiv.org/abs/2406.03766>, submitted 2024-06-06)
- **Copyright**: Copyright © 2024 Rajarshi Saha, Mohamed Seif, Michal Yemini, Andrea J. Goldsmith,
  and H. Vincent Poor
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>; legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties as set
  forth in Section 5 of CC BY 4.0.
- **Adaptation Notice**: This repository contains an AI-generated Lean 4 formalization adapted from
  the mathematical definitions, statements, and proofs of `arXiv:2406.03766v1`. No endorsement by
  the original authors or by arXiv is implied.
