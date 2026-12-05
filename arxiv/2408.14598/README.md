# Next Generation Multiple Access with Cell-Free Massive MIMO (`arXiv:2408.14598v1`)

Lean 4 formalization of the mathematical models, preliminary random-matrix and probability
results, uplink and downlink signal processing schemes, resource allocation optimization models,
and analytical case studies from *"Next Generation Multiple Access with Cell-Free Massive MIMO"*
(`arXiv:2408.14598v1`), verified under standard Lean axioms.

## Formalization Notes

This document records three minor statement discrepancies identified in the compiled LaTeX source
(`Final_CameraReady.tex`, `arXiv:2408.14598v1`) during formal verification, together with their
compiling Lean 4 counterexamples and amended statements.

---

### 1. Section II-D, Lemma 2 (`Final_CameraReady.tex` lines 1036–1041, Equation 9)

### Source Statement
In `arXiv:2408.14598v1` (`Final_CameraReady.tex`, lines 1036–1041), Lemma 2 states:

> Let $X_1, \ldots, X_n$ be independent random variables such that $\mathbb{E}\{X_i\} = \bar{x}_i$
> and $\mathtt{Var}(X_i) \leq c_i < \infty$. Then, Tchebyshev's theorem states
> $$\frac{1}{n}\sum_{n'=1}^n X_{n'} \underset{n\to\infty}{\overset{P}{\longrightarrow}} \frac{1}{n}\sum_{n'=1}^n \bar{x}_{n'}.$$

### Observation
When the variance bound $c_i$ is allowed to depend arbitrarily on the index $i$ without an
asymptotic growth constraint (such as $\frac{1}{n^2}\sum_{i=1}^n c_i \to 0$ as $n \to \infty$, or a
uniform constant bound $\mathrm{Var}(X_i) \le c < \infty$ as in Cramér's classical statement), the
sample mean does not necessarily converge in probability to its expectation. For example, if $X_i$
are independent symmetric Rademacher variables scaled by $4^i$ (so $\mathbb{E}[X_i] = 0$ and
$\mathrm{Var}(X_i) = 16^i = c_i < \infty$), the last term $X_n$ dominates the partial sum
$\sum_{i=1}^{n-1} X_i$ everywhere on the sample space, ensuring
$\left|\frac{1}{n}\sum_{i=1}^n X_i\right| \ge \frac{1}{2}$ with probability $1$ for all $n \ge 1$.

### Lean Counterexample and Amended Theorems
- **Counterexample**:
  `Papers.arxiv_2408_14598.lemma2_unbounded_variance_counterexample` in
  `Papers/arxiv_2408_14598/Fundamentals.lean` constructs independent $L^2$ random variables with
  finite index-dependent variance bounds $c_i = 16^i$ whose sample mean deviates from its mean by at
  least $1/2$ with probability $1$ for every $n$.
- **Amended theorems**:
  - `Papers.arxiv_2408_14598.lemma2_chebyshev_sampleMean_le` proves the exact non-asymptotic
    Chebyshev tail bound
    $\mathbb{P}\!\left(\left|\frac{1}{n}\sum_{i=1}^n X_i - \frac{1}{n}\sum_{i=1}^n \bar{x}_i\right| \ge \varepsilon\right) \le \frac{\sum_{i=1}^n c_i}{n^2 \varepsilon^2}$.
  - `Papers.arxiv_2408_14598.lemma2_chebyshev_tendsto_in_prob` proves convergence in probability
    under the Chebyshev variance-sum condition $\frac{1}{n^2}\sum_{i=1}^n c_i \to 0$.
  - `Papers.arxiv_2408_14598.lemma2_chebyshev_tendsto_in_prob_of_uniform` proves convergence in
    probability under a uniform variance bound $\mathrm{Var}(X_i) \le C < \infty$.

---

### 2. Section II-D, Lemma 5 (`Final_CameraReady.tex` lines 1060–1067, Equation 12)

### Source Statement
In `arXiv:2408.14598v1` (`Final_CameraReady.tex`, lines 1060–1067), Lemma 5 carries over the
opening hypothesis of Lemma 4:

> Let $\mathbf{u}$ be a complex $n\times 1$ random vector with mean $\boldsymbol{\mu}$ and
> covariance matrix $\boldsymbol{\Sigma}$ and let $\mathbf{B}$ be an $n\times n$ positive definite
> Hermitian matrix. Then, we have
> $$\mathbb{E}\big\{\big|\mathbf{u}^H \mathbf{B}\mathbf{u}\big|^2\big\} = \vert\mathrm{tr}(\boldsymbol{\Sigma}\mathbf{B})\vert^2 + \mathrm{tr}(\boldsymbol{\Sigma}\mathbf{B}\boldsymbol{\Sigma}\mathbf{B}^H).$$

### Observation
The right-hand side does not depend on the mean vector $\boldsymbol{\mu}$ and represents the
fourth-order quadratic-form identity for a zero-mean circularly symmetric complex Gaussian vector
$\mathbf{u} \sim \mathcal{CN}(\mathbf{0}, \boldsymbol{\Sigma})$ (consistent with Lemma 7 in the
same section for $\mathbf{M} = \mathbf{B}$, $\mathbf{N} = \mathbf{B}^H$). When
$\boldsymbol{\mu} \neq \mathbf{0}$, additional mean terms appear: for instance, in dimension
$n = 1$ with $\mu = 1$, $\Sigma = 1$, and $B = 1$, Lemma 4 gives
$\mathbb{E}[\mathbf{u}^H \mathbf{B} \mathbf{u}] = |\mu|^2 + \Sigma = 2$, so by Jensen's inequality
$\mathbb{E}[|\mathbf{u}^H \mathbf{B} \mathbf{u}|^2] \ge (\mathbb{E}[\mathbf{u}^H \mathbf{B} \mathbf{u}])^2 = 4$,
whereas the right-hand side of Equation (12) evaluates to $1^2 + 1 = 2$.

### Lean Counterexample and Amended Theorems
- **Counterexample**:
  `Papers.arxiv_2408_14598.lemma5_nonzero_mean_counterexample` in
  `Papers/arxiv_2408_14598/Fundamentals.lean` proves that for $\mathbf{u} \sim \mathcal{CN}((1), \mathbf{I}_1)$
  and Hermitian positive-definite $\mathbf{B} = \mathbf{I}_1$,
  $\mathbb{E}[|\mathbf{u}^H \mathbf{B} \mathbf{u}|^2] \neq |\mathrm{tr}(\boldsymbol{\Sigma}\mathbf{B})|^2 + \mathrm{tr}(\boldsymbol{\Sigma}\mathbf{B}\boldsymbol{\Sigma}\mathbf{B}^H)$.
- **Amended theorems**:
  - `Papers.arxiv_2408_14598.lemma5_properComplexGaussian_norm_quadForm_sq_eq`,
    `Papers.arxiv_2408_14598.lemma5_properComplexGaussian_norm_quadForm_sq_re_eq`, and
    `Papers.arxiv_2408_14598.lemma5_hasLaw_norm_quadForm_sq_eq` prove Equation (12) for
    $\mathbf{u} \sim \mathcal{CN}(\mathbf{0}, \boldsymbol{\Sigma})$ with any positive-semidefinite
    covariance matrix $\boldsymbol{\Sigma}$ and any complex matrix $\mathbf{B}$.

---

### 3. Section III-A, Definition 8 (`Final_CameraReady.tex` lines 1125–1127)

### Source Statement
In `arXiv:2408.14598v1` (`Final_CameraReady.tex`, lines 1125–1127), Definition 8 states:

> *(Pilot contamination):* For any pair of UEs $k$ and $t$ sharing the same pilot sequence, the
> respective channel estimates are linearly dependent as
> $\hat{\mathbf{h}}_{\ell k} = \frac{\varsigma_k \beta_{\ell k}}{\varsigma_t \beta_{\ell t}} \hat{\mathbf{h}}_{\ell t}$.

### Observation
By Equation (17) (`Final_CameraReady.tex`, line 1115), the MMSE channel estimate for UE $k$ at AP
$\ell$ is
$\hat{\mathbf{h}}_{\ell, k} = \sqrt{\tau_{u,p} \varsigma_k p_p}\,\mathbf{R}_{\ell k}\boldsymbol{\Phi}_{\ell k}^{-1}\mathbf{y}_{\ell k}$.
When UEs $k$ and $t$ share the same pilot sequence ($t \in \mathcal{P}_k$), they share the same
projected pilot vector $\mathbf{y}_{\ell k} = \mathbf{y}_{\ell t}$ and the same observation
covariance matrix $\boldsymbol{\Phi}_{\ell k} = \boldsymbol{\Phi}_{\ell t}$. Under spatially
uncorrelated fading ($\mathbf{R}_{\ell k} = \beta_{\ell k}\mathbf{I}_N$ and
$\mathbf{R}_{\ell t} = \beta_{\ell t}\mathbf{I}_N$), the proportionality constant between
$\hat{\mathbf{h}}_{\ell k}$ and $\hat{\mathbf{h}}_{\ell t}$ scales with the square root of the pilot
power control coefficients:
$$\hat{\mathbf{h}}_{\ell k} = \frac{\sqrt{\varsigma_k}\,\beta_{\ell k}}{\sqrt{\varsigma_t}\,\beta_{\ell t}}\,\hat{\mathbf{h}}_{\ell t}.$$
When both UEs transmit pilots at equal power ($\varsigma_k = \varsigma_t > 0$), both ratios simplify
to $\frac{\beta_{\ell k}}{\beta_{\ell t}}$ and coincide; when $\varsigma_k \neq \varsigma_t$, the
unsquared ratio $\frac{\varsigma_k \beta_{\ell k}}{\varsigma_t \beta_{\ell t}}$ differs from the
ratio produced by Equation (17) by a factor of $\sqrt{\varsigma_k / \varsigma_t}$.

### Lean Counterexample and Amended Theorems
- **Counterexample**:
  `Papers.arxiv_2408_14598.definition8_unequal_pilot_power_counterexample` in
  `Papers/arxiv_2408_14598/ChannelEstimationAndPrecoding.lean` verifies that for $\tau_{u,p} = p_p = \beta_{\ell k} = \beta_{\ell t} = 1$,
  $\varsigma_k = 1$, $\varsigma_t = 1/4$, and a nonzero pilot observation, Equation (17) yields
  $\hat{\mathbf{h}}_{\ell k} = 2\hat{\mathbf{h}}_{\ell t}$, whereas the ratio
  $\frac{\varsigma_k \beta_{\ell k}}{\varsigma_t \beta_{\ell t}}$ gives $4\hat{\mathbf{h}}_{\ell t}$.
- **Amended theorems**:
  - `Papers.arxiv_2408_14598.definition8_pilotContamination_corrected` proves the general
    proportionality identity
    $\hat{\mathbf{h}}_{\ell k} = \frac{\sqrt{\varsigma_k}\,\beta_{\ell k}}{\sqrt{\varsigma_t}\,\beta_{\ell t}}\,\hat{\mathbf{h}}_{\ell t}$
    for arbitrary pilot power control coefficients $\varsigma_k \ge 0$, $\varsigma_t > 0$.
  - `Papers.arxiv_2408_14598.definition8_pilotContamination_of_eq_power` proves that when
    $\varsigma_k = \varsigma_t > 0$, the identity matches the expression
    $\hat{\mathbf{h}}_{\ell k} = \frac{\varsigma_k \beta_{\ell k}}{\varsigma_t \beta_{\ell t}}\,\hat{\mathbf{h}}_{\ell t}$
    in Definition 8.

## Source & Attribution

- **Title**: *Next Generation Multiple Access with Cell-Free Massive MIMO*
- **Author(s)**: Mohammadali Mohammadi, Zahra Mobini, Hien Quoc Ngo, Michail Matthaiou
- **Copyright**: Copyright © 2024 Mohammadali Mohammadi, Zahra Mobini, Hien Quoc Ngo, Michail Matthaiou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.14598 (`arXiv:2408.14598v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview and Scope

The source paper (`Final_CameraReady.tex`, `arXiv:2408.14598v1`) provides a mathematical foundation
for Cell-Free Massive MIMO (CF-mMIMO) networks together with analytical case studies on
next-generation multiple access and physical-layer technologies:

1. **Section II (Fundamentals & Preliminary Mathematical Results, Equations 1–14, Lemmas 1–7)**:
   Spatially correlated Rayleigh fading channel model
   $\mathbf{h}_{\ell k} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R}_{\ell k})$ with macro-scale average
   channel gain $\beta_{\ell k} = \frac{1}{N}\mathrm{tr}(\mathbf{R}_{\ell k})$, TDD coherence frame
   decomposition $\tau_c = \tau_{u,p} + \tau_u + \tau_d$, downlink and uplink payload signal
   decompositions, user-centric (UC) dynamic cooperation clustering ($\mathcal{M}_k$ and
   $\mathcal{D}_\ell$ duality), and Lemmas 1–7 on random-matrix quadratic forms, Chebyshev
   convergence in probability, expected trace of inverse Wishart matrices, proper complex Gaussian
   second and fourth moments, and the expected orthogonal complement projection matrix.
2. **Section III (Signal Processing in CF-mMIMO Systems, Equations 15–34, Definition 8)**:
   Uplink orthogonal pilot training, linear MMSE channel estimation, pilot contamination linear
   dependence, centralized and distributed downlink precoding (CZF, CB, NCB, ECB, FZF, PZF, PPZF),
   the four-level uplink data detection hierarchy (Levels 4, 3, 2, 1) with Cauchy–Schwarz /
   generalized Rayleigh quotient optimality of large-scale fading decoding (LSFD), multi-antenna
   UE extensions, and downlink/uplink power control and energy efficiency optimization models.
3. **Section IV (Network-Assisted Full-Duplex CF-mMIMO Case Study, Equations 35–38)**:
   Closed-form uplink and downlink SINR and spectral efficiency under flexible/hybrid AP duplex
   mode assignment ($a_m + b_m = 1$), inter-AP cross-link interference (CLI), and UL-to-DL user
   CLI; exact structural reductions to co-time co-frequency Full-Duplex (FD, $a_m = b_m = 1$,
   $\beta_{mm} = \sigma_{\mathtt{SI}}^2$) and Half-Duplex (HD, Equations 37–38); and the greedy
   NAFD (`G-NAFD`) power control law.
4. **Section V (Non-Orthogonal Multiple Access CF-mMIMO Case Study, Equations 39–41)**:
   Power-domain NOMA cluster superposition channel estimation, imperfect successive interference
   cancellation (SIC) decoding SINR $\mathrm{SINR}_{m,k}^j$, effective rate constraint governed by
   $\mathrm{SINR}_{m,k} = \min(\mathrm{SINR}_{m,k}^k, \mathrm{SINR}_{m,k}^{k-1})$, and uniform
   intra-cluster power allocation feasibility.
5. **Section VI (Physical Layer Security Active Pilot Spoofing Case Study, Equations 42–45)**:
   MMSE channel estimation degradation under an active eavesdropper spoofing the pilot of UE $1$
   ($\boldsymbol{\psi}_E = \boldsymbol{\psi}_1$), PPZF AP partition
   $\mathcal{Z}_k \sqcup \mathcal{M}_k$, legitimate and eavesdropper SINR expressions, and the
   secrecy spectral efficiency lower bound
   $R_{\mathtt{sec}} = [\log_2((1 + \mathrm{SINR}_1)/(1 + \mathrm{SINR}_E))]^+$.
6. **Section VII (Wireless Energy Harvesting / SWIPT Case Study, Equations 46–49)**:
   Binary I-AP / E-AP operation mode selection, PPZF information SINR/SE, Boshkovska's practical
   nonlinear logistic energy harvesting model
   $\Phi_\ell(E_\ell) = (\Psi_\ell(E_\ell) - \phi\Omega)/(1 - \Omega)$ (zero input/output response,
   monotonicity, and saturation upper bound $\phi$), and sum harvested energy optimization.
7. **Section VIII (Millimeter-Wave Hybrid Beamforming, Equations 50–51)**:
   Cascaded CPU digital precoding and AP analog phase-shifter beamforming with desired-signal and
   inter-user interference decomposition.
8. **Section IX (Reconfigurable Intelligent Surface-Assisted CF-mMIMO Case Study, Equations 52–54)**:
   Unitary diagonal RIS phase-shift matrix $\boldsymbol{\Phi}(\theta)$, aggregated direct plus
   reflected channel $u_{mk} = g_{mk} + \mathbf{h}_m^H \boldsymbol{\Phi} \mathbf{z}_k$, spatial
   correlation trace variance $\delta_{mk} = \beta_{mk} + \mathrm{tr}(\boldsymbol{\Theta}_{mk})$,
   MMSE channel estimation and normalized MSE (NMSE) minimization, and closed-form uplink and
   downlink SINR and sum SE under direct-link blockage.
9. **Section X (Emerging Application Scenarios — URLLC Normalized LSFD Weights)**:
   Normalized LSFD weighting coefficients $\chi_{mk} = \beta_{mk} / \sum_{k'=1}^K \beta_{mk'}$ and
   their partition-of-unity property across UEs.

Qualitative literature survey tables (Tables I–VII), narrative discussion of future research
directions, and empirical Monte Carlo simulation plots (Figures 5, 7, 9, 11, 14) do not contain
additional mathematical theorems beyond Equations (1)–(54). Three minor statement discrepancies in
Lemma 2, Lemma 5, and Definition 8 are documented with compiling counterexamples and repaired
theorems in [Formalization Notes](#formalization-notes).

---

## Module Organization

| Module | File | Source Sections Covered |
|:--- |:--- |:--- |
| `Papers.arxiv_2408_14598` | `Papers/arxiv_2408_14598.lean` | Top-level umbrella exporting all paper modules |
| `Papers.arxiv_2408_14598.Fundamentals` | `Papers/arxiv_2408_14598/Fundamentals.lean` | Section II: Channel & TDD signal models (Eqs. 1–4), UC clustering, Lemmas 2, 4, 5, 7 (Eqs. 9, 11–12, 14) |
| `Papers.arxiv_2408_14598.RandomMatrixLemmas` | `Papers/arxiv_2408_14598/RandomMatrixLemmas.lean` | Section II-D: Random-matrix preliminaries — Lemmas 1, 3, 6 (Eqs. 5–8, 10, 13) |
| `Papers.arxiv_2408_14598.SignalProcessing` | `Papers/arxiv_2408_14598/SignalProcessing.lean` | Section III umbrella re-exporting `ChannelEstimationAndPrecoding`, `UplinkDetection`, and `MultiAntennaAndPower` |
| `Papers.arxiv_2408_14598.ChannelEstimationAndPrecoding` | `Papers/arxiv_2408_14598/ChannelEstimationAndPrecoding.lean` | Section III.A–B: Uplink training, statistical/algebraic MMSE estimation & Gaussian independence (Eqs. 15–17), Def. 8, DL precoding (CZF, CB, NCB, ECB, FZF, PZF, PPZF) |
| `Papers.arxiv_2408_14598.UplinkDetection` | `Papers/arxiv_2408_14598/UplinkDetection.lean` | Section III.C: Four-level single-antenna UE uplink detection hierarchy (Eqs. 18–27), C-MMSE optimality, complex Hermitian LSFD optimality, probabilistic bridge |
| `Papers.arxiv_2408_14598.MultiAntennaAndPower` | `Papers/arxiv_2408_14598/MultiAntennaAndPower.lean` | Section III.C–D: Multi-antenna UE MMSE-SIC capacity bounds (Eqs. 28–30), power control & energy efficiency (Eqs. 31–34) |
| `Papers.arxiv_2408_14598.DuplexAndNOMA` | `Papers/arxiv_2408_14598/DuplexAndNOMA.lean` | Section IV: NAFD/FD/HD CF-mMIMO case study (Eqs. 35–38); Section V: NOMA CF-mMIMO case study (Eqs. 39–41) |
| `Papers.arxiv_2408_14598.SecurityEnergyAndRIS` | `Papers/arxiv_2408_14598/SecurityEnergyAndRIS.lean` | Section VI: PLS active spoofing (Eqs. 42–45); Section VII: SWIPT & nonlinear EH (Eqs. 46–49); Section VIII: mmWave hybrid beamforming (Eqs. 50–51); Section IX: RIS-assisted CF-mMIMO (Eqs. 52–54); Section X: URLLC LSFD weights |

Reusable supporting theory in `PaperLib/`:

- `PaperLib.Analysis.Matrix.GeneralizedRayleighQuotient` — complex Hermitian positive-definite generalized Rayleigh quotient and rank-one SINR quotient optimality.
- `PaperLib.Probability.RandomMatrix.GaussianTraceLemma` — complex Gaussian trace lemma under uniform Euclidean operator-norm bounds (in-probability, almost sure, cross-form, squared-difference, and $p$-th moment bounds).
- `PaperLib.Probability.RandomMatrix.OrthogonalProjectionMean` — orthogonal complement projection identities and expectation for right-unitary-invariant and standard proper complex Gaussian matrices.

---

## Source-to-Lean Fidelity Table

| Source Item | Section / Page | Mathematical Statement (Informal) | Lean Declaration(s) | File | Status | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Channel Model & Average Channel Gain | Sec. II, p. 3 | $\mathbf{h}_{\ell k} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R}_{\ell k})$, $\beta_{\ell k} = \frac{1}{N}\mathrm{tr}(\mathbf{R}_{\ell k}) = \frac{1}{N}\mathbb{E}[\|\mathbf{h}_{\ell k}\|^2]$ | `avgChannelGain`, `avgChannelGain_smul_one`, `inv_mul_integral_norm_sq_properComplexGaussianMeasure_zero_eq_avgChannelGain_re` | `Papers/arxiv_2408_14598/Fundamentals.lean` | Formalized | Evaluated against `properComplexGaussianMeasure` |
| TDD Coherence Block | Sec. II-B, p. 4 | $\tau_c = B_c T_c = \tau_{u,p} + \tau_u + \tau_d$ | `coherenceBlockSamples`, `IsValidTDDCoherenceBlock`, `IsValidTDDCoherenceBlock.τd_lt_τc`, `IsValidTDDCoherenceBlock.τu_lt_τc` | `Papers/arxiv_2408_14598/Fundamentals.lean` | Formalized | Exact coherence sample budget |
| Eq. (1) & DL Power Constraint | Sec. II-B1, p. 4 | $\mathbf{s}_\ell^{\mathtt{dl}} = \sqrt{\rho_d}\sum_{k=1}^K \sqrt{\eta_{\ell k}}\mathbf{w}_{\ell k} s_k^{\mathtt{dl}}$, $\mathbb{E}[\|\mathbf{s}_\ell^{\mathtt{dl}}\|^2] = \rho_d \sum_k \eta_{\ell k}\mathbb{E}[\|\mathbf{w}_{\ell k}\|^2] \le \rho_d$ | `normalizedSNR`, `dlTransmitSignal`, `dlExpectedTransmitPower`, `SatisfiesDLPowerConstraint`, `satisfiesDLPowerConstraint_iff_sum_le_one`, `integral_norm_sq_dlTransmitSignal_eq` | `Papers/arxiv_2408_14598/Fundamentals.lean` | Formalized | Bochner integral derivation of transmit power |
| Eq. (2) DL Received Signal | Sec. II-B1, p. 4 | $y_k^{\mathtt{dl}} = \sqrt{\rho_d}\sum_\ell \sqrt{\eta_{\ell k}}\mathbf{h}_{\ell k}^H \mathbf{w}_{\ell k} s_k^{\mathtt{dl}} + \sum_{k'\neq k}\sqrt{\rho_d}\sum_\ell \sqrt{\eta_{\ell k'}}\mathbf{h}_{\ell k}^H \mathbf{w}_{\ell k'} s_{k'}^{\mathtt{dl}} + n_k^{\mathtt{dl}}$ | `dlEffectiveChannelGain`, `dlReceivedSignal`, `dlReceivedSignal_eq_desired_add_interference_add_noise` | `Papers/arxiv_2408_14598/Fundamentals.lean` | Formalized | Exact desired + interference + noise decomposition |
| Eqs. (3)–(4) UL Received & Combined Signal | Sec. II-B2, p. 4 | $\mathbf{y}_\ell^{\mathtt{ul}} = \sum_{k=1}^K \sqrt{\rho_u \varsigma_k}\mathbf{h}_{\ell k} s_k^{\mathtt{ul}} + \mathbf{n}_\ell^{\mathtt{ul}}$ and local linear combining $\mathbf{v}_{\ell k}^H \mathbf{y}_\ell^{\mathtt{ul}}$ | `ulReceivedSignal`, `ulLocalCombined`, `ulLocalCombined_eq_desired_add_interference_add_noise` | `Papers/arxiv_2408_14598/Fundamentals.lean` | Formalized | Exact desired + interference + noise decomposition |
| User-Centric (UC) Clustering | Sec. II-C, pp. 4–5 | Serving AP set $\mathcal{M}_k = \{\ell \mid k \in \mathcal{D}_\ell\}$ and cluster restriction of Eqs. (1)–(2) | `ucServingAPs`, `mem_ucServingAPs_iff`, `ucMaskedVectors`, `dlTransmitSignal_eq_sum_cluster`, `dlEffectiveChannelGain_eq_sum_ucServingAPs` | `Papers/arxiv_2408_14598/Fundamentals.lean` | Formalized | Bipartite AP–UE association duality |
| Lemma 1 (Trace Lemma, Eqs. 5–8) | Sec. II-D, p. 5 | For independent $\mathbf{x}, \mathbf{w} \sim \mathcal{CN}(\mathbf{0}, \frac{1}{M}\mathbf{I}_M)$ and uniformly spectral-norm-bounded $\mathbf{A}_M$: $\mathbf{x}^H \mathbf{A}_M \mathbf{x} - \frac{1}{M}\mathrm{tr}(\mathbf{A}_M) \to 0$ (in prob. & a.s.), $\mathbf{x}^H \mathbf{A}_M \mathbf{w} \to 0$, $\mathbb{E}[\|(\mathbf{x}^H \mathbf{A}_M \mathbf{x})^2 - (\frac{1}{M}\mathrm{tr}(\mathbf{A}_M))^2\|^2] \to 0$, and $\mathbb{E}[\|\mathbf{x}^H \mathbf{A}_M \mathbf{x} - \frac{1}{M}\mathrm{tr}(\mathbf{A}_M)\|^p] = \mathcal{O}(M^{-p/2})$ | `lemma1_opNorm_le_iff`, `lemma1_traceLemma_tendsto_in_prob`, `lemma1_traceLemma_ae_tendsto`, `lemma1_traceLemma_cross_l2_eq`, `lemma1_traceLemma_cross_l2_le`, `lemma1_traceLemma_cross_tendsto_in_prob`, `lemma1_traceLemma_sq_diff_tendsto_zero`, `lemma1_traceLemma_moment_bound`, `lemma1_traceLemma_isBigO_moment`, `lemma1_nonHermitian_witness` | `Papers/arxiv_2408_14598/RandomMatrixLemmas.lean` | Formalized | Exact Euclidean spectral norm bound; Eq. (8) source text prints $N^{p/2}$ for $M^{p/2}$ |
| Lemma 2 (Chebyshev LLN, Eq. 9) | Sec. II-D, p. 5 | Sample-mean convergence in probability for independent RVs with bounded variance | `lemma2_chebyshev_sampleMean_le`, `lemma2_chebyshev_tendsto_in_prob`, `lemma2_chebyshev_tendsto_in_prob_of_uniform`, `lemma2_unbounded_variance_counterexample` | `Papers/arxiv_2408_14598/Fundamentals.lean` | Formalized (with formalization note) | See `## Formalization Notes` Item 1 for rate condition $\frac{1}{n^2}\sum_{i=1}^n c_i \to 0$ |
| Lemma 3 (Inverse Wishart Trace, Eq. 10) | Sec. II-D, p. 5 | $\mathbb{E}[\mathrm{tr}(\mathbf{X}^{-1})] = \frac{K}{N - K}$ for $K \times K$ central complex Wishart matrix with $N > K$ degrees of freedom and covariance $\mathbf{I}_K$ | `lemma3_complexWishart_inv_eq`, `lemma3_complexWishart_trace_inv_eq`, `lemma3_complexWishart_trace_inv_re_eq`, `lemma3_complexWishart_trace_inv_hasLaw`, `lemma3_realWishart_trace_inv_eq`, `lemma3_complexWishart_witness` | `Papers/arxiv_2408_14598/RandomMatrixLemmas.lean` | Formalized | Evaluated on `stdComplexWishartMeasure`; also includes distinct real Wishart complement |
| Lemma 4 (Quadratic Form Mean, Eq. 11) | Sec. II-D, p. 5 | $\mathbb{E}[\mathbf{u}^H \mathbf{B} \mathbf{u}] = \boldsymbol{\mu}^H \mathbf{B} \boldsymbol{\mu} + \mathrm{tr}(\mathbf{B}\boldsymbol{\Sigma})$ for mean $\boldsymbol{\mu}$ and covariance $\boldsymbol{\Sigma}$ | `complexMeanVec`, `complexCovMatrix`, `lemma4_integral_quadForm_eq`, `lemma4_properComplexGaussian_quadForm_eq` | `Papers/arxiv_2408_14598/Fundamentals.lean` | Formalized | Proved for general $L^2$ random vectors and specialized to $\mathcal{CN}(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ |
| Lemma 5 (Quadratic Form 2nd Moment, Eq. 12) | Sec. II-D, p. 5 | $\mathbb{E}[\|\mathbf{u}^H \mathbf{B} \mathbf{u}\|^2] = \|\mathrm{tr}(\boldsymbol{\Sigma}\mathbf{B})\|^2 + \mathrm{tr}(\boldsymbol{\Sigma}\mathbf{B}\boldsymbol{\Sigma}\mathbf{B}^H)$ for $\mathbf{u} \sim \mathcal{CN}(\mathbf{0}, \boldsymbol{\Sigma})$ | `lemma5_properComplexGaussian_norm_quadForm_sq_eq`, `lemma5_properComplexGaussian_norm_quadForm_sq_re_eq`, `lemma5_hasLaw_norm_quadForm_sq_eq`, `lemma5_nonzero_mean_counterexample` | `Papers/arxiv_2408_14598/Fundamentals.lean` | Formalized (with formalization note) | See `## Formalization Notes` Item 2 for zero-mean Gaussian condition |
| Lemma 6 (Orthogonal Projection Expectation, Eq. 13) | Sec. II-D, p. 5 | For $\mathbf{B} = \mathbf{I}_M - \mathbf{R}^H(\mathbf{R}\mathbf{R}^H)^{-1}\mathbf{R}$, $\mathbb{E}[\mathbf{B}] = \frac{M - N}{M}\mathbf{I}_M$ ($M > N$) | `orthogonalComplementProj`, `lemma6_orthogonalComplementProj_isHermitian`, `lemma6_orthogonalComplementProj_mul_self`, `lemma6_posSemidef_orthogonalComplementProj`, `lemma6_mul_orthogonalComplementProj_eq_zero`, `lemma6_trace_orthogonalComplementProj_eq`, `lemma6_integral_orthogonalComplementProj_of_rightUnitaryInvariant`, `lemma6_integral_orthogonalComplementProj_stdComplexGaussian`, `lemma6_integral_orthogonalComplementProj_hasLaw`, `lemma6_orthogonalComplementProj_witness` | `Papers/arxiv_2408_14598/RandomMatrixLemmas.lean` | Formalized | Proved for general right-unitary-invariant laws and standard proper complex Gaussian matrices |
| Lemma 7 (Product of Quadratic Forms, Eq. 14) | Sec. II-D, p. 5 | For $\mathbf{x} \sim \mathcal{CN}(\mathbf{0}, \bar{\mathbf{R}})$, $\mathbb{E}[\mathbf{x}^H \mathbf{M} \mathbf{x} \mathbf{x}^H \mathbf{N} \mathbf{x}] = \mathrm{tr}(\bar{\mathbf{R}}\mathbf{M}\bar{\mathbf{R}}\mathbf{N}) + \mathrm{tr}(\bar{\mathbf{R}}\mathbf{M})\mathrm{tr}(\bar{\mathbf{R}}\mathbf{N})$ | `lemma7_properComplexGaussian_quadForm_mul_eq`, `lemma7_hasLaw_quadForm_mul_eq` | `Papers/arxiv_2408_14598/Fundamentals.lean` | Formalized | Derived from 4th-order proper complex Gaussian Isserlis/Wick theorem |
| Eqs. (15)–(17) Uplink Training & MMSE Estimation | Sec. III-A, pp. 5–6 | Orthogonal pilot inner product, pilot projection $\mathbf{y}_{\ell k}$, MMSE estimator $\hat{\mathbf{h}}_{\ell k} = \sqrt{\tau_{u,p}\varsigma_k p_p}\mathbf{R}_{\ell k}\boldsymbol{\Phi}_{\ell k}^{-1}\mathbf{y}_{\ell k}$, estimate/error Gaussian laws and independence, and rank deficiency | `IsMutuallyOrthogonalPilotSet`, `coPilotSet`, `pilotInnerProduct_eq`, `exists_pilot_reuse_of_card_lt`, `ulReceivedPilotMatrix`, `ulProjectedPilotSignal_eq_closedForm`, `map_ulProjectedPilotNoise_properComplexGaussianMeasure`, `mmseObservationCov`, `mmseChannelEstimate`, `mmseEstimateCov_add_mmseErrorCov`, `mmseError_crossCov_eq_zero`, `mmseError_cov_eq_mmseErrorCov`, `map_mmseChannelEstimate_properComplexGaussianMeasure`, `map_mmseError_properComplexGaussianMeasure`, `indepFun_mmseChannelEstimate_mmseError`, `indepFun_mmseChannelEstimate_mmseError_of_hasLaw`, `mmseChannelEstimate_uncorrelated_eq`, `mmseChannelEstimateMatrix_rank_lt_of_card_lt` | `Papers/arxiv_2408_14598/ChannelEstimationAndPrecoding.lean` | Formalized | Proves projected noise law, MMSE estimate/error Gaussian laws, full stochastic independence, and rank deficiency when $\tau_{u,p} < K$ |
| Definition 8 (Pilot Contamination) | Sec. III-A, p. 6 | Linear dependence of channel estimates $\hat{\mathbf{h}}_{\ell k}$ and $\hat{\mathbf{h}}_{\ell t}$ for UEs sharing a pilot sequence | `definition8_pilotContamination_corrected`, `definition8_pilotContamination_of_eq_power`, `definition8_unequal_pilot_power_counterexample` | `Papers/arxiv_2408_14598/ChannelEstimationAndPrecoding.lean` | Formalized (with formalization note) | See `## Formalization Notes` Item 3 for $\sqrt{\varsigma_k/\varsigma_t}$ scaling |
| Downlink Precoding (CZF, CB, NCB, ECB, FZF, PZF, PPZF) | Sec. III-B, p. 6 | Centralized ZF ($\hat{\mathbf{G}}^T \mathbf{W}^{\mathtt{CZF}} = \mathbf{I}_K$), distributed CB/NCB/ECB ($\mathbf{w}_{\ell k}^{\mathtt{ECB}} = \hat{\mathbf{h}}_{\ell k}/\|\hat{\mathbf{h}}_{\ell k}\|^2$), and local FZF/PZF/PPZF orthogonality | `czfPrecoder`, `transpose_mul_czfPrecoder`, `czfPrecoder_equalPower_orthogonal`, `cbPrecoder`, `ncbPrecoder`, `ecbPrecoder`, `ncbPrecoder_vecNormSq_eq_one`, `star_dotProduct_ecbPrecoder_eq_one`, `fzfMatrix`, `conjTranspose_mul_fzfMatrix`, `pzfPrecoder_strong_zero_intragroup_interference`, `ppzfProjectionMatrix`, `ppzfProtectivePrecoder`, `ppzfPrecoder_weak_zero_interference_to_strong` | `Papers/arxiv_2408_14598/ChannelEstimationAndPrecoding.lean` | Formalized | Exact zero-forcing, equal-power orthogonality, ECB unit-gain, and orthogonal-complement cancellation identities |
| Eqs. (18)–(27) Uplink Detection Levels 4, 3, 2, 1 & LSFD Optimality | Sec. III-C, pp. 7–8 | Level 4 C-MMSE (Eqs. 18–20), Level 3 L-MMSE/LP-MMSE & full complex Hermitian LSFD generalized Rayleigh quotient maximization (Eqs. 21–26), Level 2 uniform combining (Eq. 27), Level 1 small-cell | `ulLevel4Estimate_eq_inner`, `cmmseCombiner`, `ulLevel4ConditionalSINR_le_cmmse`, `cmmseCombiner_minimizes_mseQuadForm`, `ulLevel4InstantaneousSINR`, `ulLevel4InstantaneousSE`, `exists_cmmse_level4_witness`, `ulLocalEstimate`, `mrLocalCombiner`, `lmmseCombiner`, `lpmmseCombiner_univ_eq_lmmseCombiner`, `ulLSFDEstimate_eq_decomp`, `ulLevel3SINR`, `ulLevel3SE`, `optimalLSFDWeight`, `ulLevel3SINR_optimalLSFDWeight_eq`, `ulLevel3SINR_le_optimalLSFDWeight`, `ulLevel3SE_le_optimalLSFDWeight`, `ulLevel2SINR`, `ulLevel2SE`, `ulLevel3SE_const_eq_ulLevel2SE`, `ulLevel2SE_le_ulLevel3SE_optimalLSFDWeight`, `probLSFDChannelOuter_posSemidef`, `ulLevel2SINR_prob_eq`, `ulLevel1SingletonSE_eq`, `exists_nonDiagonal_lsfd_witness` | `Papers/arxiv_2408_14598/UplinkDetection.lean` | Formalized | Proves C-MMSE SINR/MSE optimality, full complex Hermitian generalized Rayleigh quotient LSFD optimality, probabilistic Level-3/Level-2 bridge, and non-diagonal witness |
| Eqs. (28)–(30) Multi-Antenna UE Uplink Detection | Sec. III-C, p. 8 | Multi-antenna UE ($L$ antennas) Level 4 and Level 3 MMSE-SIC capacity bounds and optimal matrix LSFD | `SatisfiesUEMatrixPowerConstraint`, `ulMultiAntennaReceivedSignal`, `ulMultiAntennaLevel4D`, `ulMultiAntennaLevel4Sigma`, `ulMultiAntennaCMMSE`, `ulMultiAntennaLevel4InstantaneousSE`, `ulMultiAntennaLevel4InstantaneousSE_nonneg`, `ulMultiAntennaLMMSE`, `ulMultiAntennaOptimalLSFD`, `ulMultiAntennaLevel3SE`, `ulMultiAntennaLevel3SE_nonneg`, `exists_multiAntennaUE_witness` | `Papers/arxiv_2408_14598/MultiAntennaAndPower.lean` | Formalized | Matrix log-det capacity bounds ($\mathbf{I}_L$ dimension matches $L \times L$ matrices) with nonnegativity/positivity and witness |
| Eqs. (31)–(34) Power Control & Energy Efficiency | Sec. III-D, pp. 8–9 | Max-min fairness (Eq. 31), sum-SE (Eq. 32), proportional fairness / geometric mean (Eq. 33), and total EE with traffic-dependent fronthaul power (Eq. 34) | `IsDLPowerControlFeasible`, `dlMaxMinUtility`, `dlSumSEUtility`, `card_mul_dlMaxMinUtility_le_dlSumSEUtility`, `dlProportionalFairnessUtility`, `dlProportionalFairnessUtility_eq_logb_prod`, `apFronthaulPower`, `totalNetworkPower`, `totalEnergyEfficiency`, `totalEnergyEfficiency_le_inv_sum_fronthaulTrafficPower`, `exists_dlPowerControl_feasible_witness` | `Papers/arxiv_2408_14598/MultiAntennaAndPower.lean` | Formalized | Includes asymptotic fronthaul EE ceiling and concrete feasibility witness |
| Eqs. (35)–(38) NAFD, FD, and HD CF-mMIMO Case Study | Sec. IV-B, pp. 11–12 | NAFD uplink/downlink SINR and SE optimization (Eqs. 35–36), FD special case, HD reduction (Eqs. 37–38), and `G-NAFD` power allocation | `nafdMMSEGamma`, `nafdUplinkSINR`, `nafdUplinkSE`, `nafdDownlinkSINR`, `nafdDownlinkSE`, `nafdSumSE`, `IsNAFDFeasible`, `nafdSumSE_ge_qos_sum`, `fdInterAPBeta`, `fdUplinkSE`, `fdDownlinkSE`, `nafdUplinkSE_all_ones_eq_fdUplinkSE`, `nafdDownlinkSE_all_ones_eq_fdDownlinkSE`, `hdDownlinkSINR`, `hdUplinkSINR`, `nafdDownlinkSINR_eq_hdDownlinkSINR_of_zero_cli`, `nafdUplinkSINR_eq_hdUplinkSINR_of_zero_cli`, `gNafdTheta`, `gNafdTheta_satisfies_perAP_power`, `exists_nafd_feasible_witness` | `Papers/arxiv_2408_14598/DuplexAndNOMA.lean` | Formalized | Includes concrete feasible multi-AP witness |
| Eqs. (39)–(41) NOMA CF-mMIMO Case Study | Sec. V-B, pp. 13–14 | Superposition cluster channel MMSE estimate (Eq. 39), power optimization (Eq. 40), and imperfect-SIC decoding SINR (Eq. 41) | `nomaClusterChannel`, `nomaClusterBetaSum`, `nomaMMSECoeff`, `nomaMMSEEstimate`, `nomaMMSEVariance_eq_nafdMMSEGamma`, `nomaTransmitSignal`, `nomaReceivedSignal`, `nomaDecodingSINR`, `nomaFinalSINR`, `nomaFinalSE`, `IsNOMAFeasible`, `nomaUniformPower_isFeasible`, `exists_noma_feasible_witness` | `Papers/arxiv_2408_14598/DuplexAndNOMA.lean` | Formalized | Includes concrete feasible multi-cluster witness |
| Eqs. (42)–(45) PLS Active Pilot Spoofing Case Study | Sec. VI-B, pp. 15–16 | MMSE estimate variance under active spoofing (Eq. 42), DL signals (Eq. 43), PPZF legitimate and Eve SINRs (Eq. 44), and secrecy SE lower bound (Eq. 45) | `plsLegitimateGamma`, `plsLegitimateGamma_target_lt_uncontaminated`, `plsEveAlpha`, `plsEveGamma_eq`, `plsLegitimateReceivedSignal_eq_desired_add_interference_add_noise`, `plsEveReceivedSignal`, `plsPZFAPs`, `plsMRTAPs`, `disjoint_plsPZFAPs_plsMRTAPs`, `card_plsPZFAPs_add_card_plsMRTAPs`, `sum_plsPZFAPs_eq_sum_plsDelta`, `plsLegitimateSINR`, `plsEveSINR`, `plsSecrecySE`, `plsSecrecySE_pos_iff` | `Papers/arxiv_2408_14598/SecurityEnergyAndRIS.lean` | Formalized | Proves strict MMSE variance loss under active spoofing and positive secrecy condition |
| Eqs. (46)–(49) SWIPT & Nonlinear Logistic Energy Harvesting | Sec. VII-B, pp. 17–18 | Mode-selected AP transmit signal (Eq. 46), sum harvested energy optimization (Eq. 47), PPZF IU SE (Eq. 48), and Boshkovska's nonlinear logistic EH model (Eq. 49) | `wiptInfoSignal`, `wiptEnergySignal`, `wiptTransmitSignal_of_one`, `wiptTransmitSignal_of_zero`, `wiptInfoSINR`, `wiptInfoSE`, `ehZeroOffset`, `ehLogisticRaw`, `ehHarvestedEnergy`, `ehHarvestedEnergy_zero`, `ehHarvestedEnergy_strictMono`, `ehHarvestedEnergy_nonneg`, `ehHarvestedEnergy_lt_phi`, `wiptSumHarvestedEnergy`, `IsWIPTFeasible`, `wiptSumHarvestedEnergy_ge_sum_gamma`, `wiptBenchmark2InfoEta_sum_eq`, `exists_wipt_feasible_witness` | `Papers/arxiv_2408_14598/SecurityEnergyAndRIS.lean` | Formalized | `wiptInfoSE` includes standard `1 +` inside $\log_2(1 + \mathrm{SINR})$ (typographically omitted in Eq. 48); proves zero response, strict monotonicity, saturation bound, and feasibility |
| Eqs. (50)–(51) mmWave Hybrid Beamforming | Sec. VIII-A1, p. 18 | Cascaded digital precoder $\mathbf{f}_{mk}$ and analog phase-shifter matrix $\mathbf{F}_{\mathrm{RF}_m}$ received signal decomposition | `mmWaveDigitalSignal`, `mmWaveHybridTransmitSignal`, `IsPhaseShifterMatrix`, `mmWaveReceivedSignal`, `mmWaveReceivedSignal_eq_desired_add_interference_add_noise` | `Papers/arxiv_2408_14598/SecurityEnergyAndRIS.lean` | Formalized | Desired signal + inter-user interference + AWGN decomposition |
| Eqs. (52)–(54) RIS-Assisted CF-mMIMO Case Study | Sec. IX-B, pp. 20–21 | Unitary RIS phase matrix $\boldsymbol{\Phi}$, aggregated channel variance $\mathbb{E}[\|u_{mk}\|^2] = \delta_{mk}$, MMSE estimation, total NMSE minimization (Eq. 52), and covariance-linked UL/DL SINR closed forms (Eqs. 53–54) | `risPhaseShiftMatrix`, `IsValidRISPhase`, `risPhaseShiftMatrix_conjTranspose_mul_self`, `risAggregatedChannel`, `risThetaMatrix`, `risThetaMatrix_of_scalar_left`, `risDelta`, `integral_norm_sq_risAggregatedChannel_eq`, `risMMSECoeff`, `risMMSEGamma_eq`, `risErrorVariance_eq`, `risNMSE_eq_one_sub`, `risNMSE_pos`, `risNMSE_le_one`, `risTotalNMSE`, `risUplinkSINRFromCov`, `risUplinkSINRFromCov_eq`, `risUplinkSINRFromCov_nonneg`, `risDownlinkSINRFromCov`, `risDownlinkSINRFromCov_eq`, `risDownlinkSINRFromCov_nonneg`, `risSumUplinkSE`, `risSumDownlinkSE`, `risDirectBeta` | `Papers/arxiv_2408_14598/SecurityEnergyAndRIS.lean` | Formalized | Proves $\mathbb{E}[\|g_{mk} + \mathbf{h}_m^H \boldsymbol{\Phi} \mathbf{z}_k\|^2] = \delta_{mk}$ directly and links UL/DL SINRs to spatial covariance matrices |
| URLLC Normalized LSFD Weights | Sec. X-A1, p. 22 | Simple normalized LSFD weighting coefficient $\chi_{mk} = \beta_{mk}/\sum_{k'=1}^K \beta_{mk'}$ | `urllcNormalizedLSFDWeight`, `urllcNormalizedLSFDWeight_nonneg`, `sum_urllcNormalizedLSFDWeight_eq_one` | `Papers/arxiv_2408_14598/SecurityEnergyAndRIS.lean` | Formalized | Non-negativity and partition of unity across UEs |

---

## Verification

All declarations in `Papers.arxiv_2408_14598` and its supporting `PaperLib` modules compile
with zero `sorry`s and depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). To verify from the workspace root:

```bash
lake build --no-ansi -q \
  PaperLib.Analysis.Matrix.GeneralizedRayleighQuotient \
  PaperLib.Probability.RandomMatrix.GaussianTraceLemma \
  PaperLib.Probability.RandomMatrix.OrthogonalProjectionMean \
  Papers.arxiv_2408_14598
lake exe runLinter --no-build \
  PaperLib.Analysis.Matrix.GeneralizedRayleighQuotient \
  PaperLib.Probability.RandomMatrix.GaussianTraceLemma \
  PaperLib.Probability.RandomMatrix.OrthogonalProjectionMean \
  Papers.arxiv_2408_14598
lake env .lake/build/bin/module-system \
  PaperLib.Analysis.Matrix.GeneralizedRayleighQuotient \
  PaperLib.Probability.RandomMatrix.GaussianTraceLemma \
  PaperLib.Probability.RandomMatrix.OrthogonalProjectionMean \
  Papers.arxiv_2408_14598
```
