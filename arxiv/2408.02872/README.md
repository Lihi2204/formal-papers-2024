# Formalization of `arXiv:2408.02872v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Rate-Splitting for Joint Unicast and Multicast Transmission in LEO
Satellite Networks with Non-Uniform Traffic Demand* (`arXiv:2408.02872v1`) by Jaehyup Seong, Juha
Park, Dong-Hyun Jung, Jeonghun Park, and Wonjae Shin.

## Source & Attribution

- **Title**: *Rate-Splitting for Joint Unicast and Multicast Transmission in LEO Satellite Networks with Non-Uniform Traffic Demand*
- **Author(s)**: Jaehyup Seong, Juha Park, Dong-Hyun Jung, Jeonghun Park, Wonjae Shin
- **Copyright**: Copyright © 2024 Jaehyup Seong, Juha Park, Dong-Hyun Jung, Jeonghun Park, Wonjae Shin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.02872 (`arXiv:2408.02872v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: Every declaration lives in `namespace Papers.arxiv_2408_02872`, exported via
  `Papers/arxiv_2408_02872.lean`.
- **Coverage**: Formalizes Sections II, III, Appendices A and B, and the mathematical models,
  baseline reductions (`LDM-RM-NOUM` and `RM-OUM`), default regularization weight $\eta_{\sf mc}$,
  Mean Absolute Error (MAE) metric (Eq. (58)), and multi-user LEO uniform planar array (UPA) system
  instantiation of Section IV. Empirical Monte Carlo CDF/AMAE simulation curves over random user
  realizations (Figures 2–12) are numerical evaluations outside theorem statements. Minor notational
  discrepancies in `arXiv:2408.02872v1` are documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `ChannelModel.lean` | Section II-A | Ray-tracing multi-path signal, TDoA, Kronecker-product UPA steering vectors, link-budget average channel power, Rician fading second-moment identity, and $K$-factor asymptotics |
| `SignalModel.lean` | Section II-B | RSMA transmit/receive signal model, instantaneous SINR rates, concavity of $x \mapsto \log_2(1 + ax/(bx+c))$, and Footnote 1 Jensen ergodic upper bounds |
| `ProblemFormulation.lean` | Sections II-C & III-A | Rate-matching Problem $\mathscr{P}_1$, Remark 1 QoS feasibility comparison, Hermitian positive-definite block matrices $\mathbf{A}_k^{\sf c}, \mathbf{B}_k^{\sf c}, \mathbf{A}_k^{\sf p}, \mathbf{B}_k^{\sf p}$, and $\mathscr{P}_1 \leftrightarrow \mathscr{P}_2 \leftrightarrow \mathscr{P}_3$ equivalences |
| `LogSumExpPortion.lean` | Sections III-A & III-B | LogSumExp smooth minimum bounds and $\alpha \to 0^+$ limit, fractional common-rate portions, $\mathscr{P}_4 \leftrightarrow \mathscr{P}_5$ equivalence, and KKT eigenvalue scalars $\lambda, \lambda_{\sf num}, \lambda_{\sf den}$ |
| `KktPrecoder.lean` | Section III-B Step I & Appendix A | **Lemma 1**: Fréchet derivatives of Hermitian quadratic forms, Rayleigh log-ratios, and LogSumExp common rates; positive definiteness and block-diagonal structure of $\mathbf{A}, \mathbf{B}$; precoder NEPv equivalence |
| `KktPortion.lean` | Section III-B Step II & Appendix B | **Lemma 2**: Fréchet derivative of portion ratios; diagonal positive-definite structure of $\mathbf{D}, \mathbf{E}$; portion NEPv stationarity sufficiency and full equivalence |
| `PowerIteration.lean` | Section III-B Step IV & Remarks 2–3 | Generic GPI operator and fixed-point eigenvector equivalence, Algorithm 1 stopping criterion, Remark 2 eigenbasis convergence, NEPv Taylor `IsLittleO` expansion, and Parseval bounds, and Remark 3 diagonal/block-diagonal inversions |
| `NepvKkt.lean` | Section III-B Step III & Remark 3 | Joint state indexing and dimension analysis, block-diagonal positive-definite matrices $\mathbf{U}, \mathbf{W}$, concrete submatrix inversions of $\mathbf{B}, \mathbf{E}, \mathbf{U}$, and product-space joint Fréchet KKT equivalence |
| `NepvAlgorithm.lean` | Section III-B Step IV & Algorithm 1 | Concrete `GPI-RS-NOUM` iteration on Euclidean $\ell_2$ space, invariant preservation across all iterates, fixed-point equivalence with the combined NEPv, and Algorithm 1 instantaneous unicast/multicast output rates |
| `BenchmarkEvaluation.lean` | Remark 4 & Section IV | Default $\eta_{\sf mc}$, `LDM-RM-NOUM` reduction and RSMA objective dominance, `RM-OUM` half-resource rates, Mean Absolute Error (MAE), and concrete multi-user $2 \times 2$ UPA LEO satellite witness |

## Main Results & Source Correspondence

- **Section II-A Channel Model (`ChannelModel.lean`)**:
  - `leoChannelCoeff_eq_mul_gain_steering`: delay-Doppler factorization of the multi-path channel.
  - `leoArrayResponse_eq_leoSteeringElem_compl_azimuth`, `sum_norm_sq_leoArrayResponse`: half-wavelength UPA Kronecker response and squared norm $N_{\sf t}^x N_{\sf t}^y$.
  - `leoRician_integral_normSq_eq_gamma`, `leoRicianVar_tendsto_zero`, `leoRicianMean_sq_tendsto_gamma`: Rician $\mathbb{E}[|g_k|^2] = \gamma_k$ identity and $\kappa_k \to \infty$ LoS convergence.
- **Section II-B Ergodic Upper Bounds (`SignalModel.lean`)**:
  - `concaveOn_rsmaSinrLogRate`, `rsmaErgodicCommonRate_le_upper`, `rsmaErgodicPrivateRate_le_upper`: Footnote 1 concavity and Jensen upper bounds $\mathbb{E}[R_{{\sf c},k}] \le \bar{R}_{{\sf c},k}$, $\mathbb{E}[R_{{\sf p},k}] \le \bar{R}_{{\sf p},k}$.
- **Sections II-C & III-A Problem Reformulations (`ProblemFormulation.lean`, `LogSumExpPortion.lean`)**:
  - `not_isNoumQosFeasible_of_gt_commonRateBar` vs. `exists_isNoumP1Feasible`: Remark 1 contrast between QoS-constrained infeasibility and unconditional $\mathscr{P}_1$ feasibility.
  - `isNoumP2Feasible_noumStackPrecoder_iff`, `IsNoumP3Feasible.exists_isNoumP2Feasible`: exact $\mathscr{P}_1 \leftrightarrow \mathscr{P}_2 \leftrightarrow \mathscr{P}_3$ reformulations via positive-definite Rayleigh quotients.
  - `noumLogSumExp_ge_infi`, `noumLogSumExp_le_infi_add`, `noumLogSumExp_tendsto_infi`: LogSumExp sandwich bounds and $\alpha \to 0^+$ convergence to $\min_i r_i$.
  - `isNoumP4Feasible_noumCommonPortion`, `IsNoumP4Feasible.exists_noumCommonPortion`: $\mathscr{P}_4 \leftrightarrow \mathscr{P}_5$ fractional common-rate equivalence.
- **Section III-B & Appendices A–B KKT-to-NEPv Theory (`KktPrecoder.lean`, `KktPortion.lean`, `NepvKkt.lean`)**:
  - **Lemma 1** (`noumKktPrecoder_iff`): $\nabla_{\bar{\mathbf{f}}} f(\bar{\mathbf{f}}, \mathbf{v}) = 0 \iff \mathbf{B}(\bar{\mathbf{f}}, \mathbf{v})^{-1}\mathbf{A}(\bar{\mathbf{f}}, \mathbf{v})\bar{\mathbf{f}} = \lambda(\bar{\mathbf{f}}, \mathbf{v})\bar{\mathbf{f}}$.
  - **Lemma 2** (`noumKktPortion_of_eigenvector`, `noumKktPortion_iff`): $\mathbf{E}(\bar{\mathbf{f}}, \mathbf{v})^{-1}\mathbf{D}(\bar{\mathbf{f}}, \mathbf{v})\mathbf{v} = \lambda(\bar{\mathbf{f}}, \mathbf{v})\mathbf{v}$ implies $\nabla_{\mathbf{v}} f(\bar{\mathbf{f}}, \mathbf{v}) = 0$, with full equivalence whenever the LogSumExp common rate is nonzero.
  - **Step III Combined NEPv** (`noumCombinedNepv_iff`, `noumJointKkt_of_combinedNepv`, `noumJointKkt_iff_combinedNepv`): joint product-space Fréchet KKT stationarity equivalence with $\mathbf{U}(\bar{\mathbf{f}}, \mathbf{v})^{-1}\mathbf{W}(\bar{\mathbf{f}}, \mathbf{v})\mathbf{z} = \lambda(\bar{\mathbf{f}}, \mathbf{v})\mathbf{z}$ and order-reversing objective relation $\lambda = \exp(-f)$ (`noumLambda_le_iff_noumP5Objective_ge`).
- **Step IV `GPI-RS-NOUM`, Remarks 2–4, & Section IV (`PowerIteration.lean`, `NepvAlgorithm.lean`, `BenchmarkEvaluation.lean`)**:
  - `gpiPowerIteration_direction_tendsto`, `gpiTaylorProjection_isLittleO`, `gpiNonLeadingProjection_le_norm_sub_sq`: Remark 2 power-iteration convergence, first-order NEPv Taylor expansion, and Parseval contraction bounds.
  - `noumMatrixBKkt_inv_eq_blockDiag`, `noumMatrixEKkt_inv_eq_diagonal`, `noumMatrixUKkt_inv_eq_fromBlocks`: Remark 3 concrete $(K+1)$-block and diagonal inversions.
  - `noumGpiIterate_invariants`, `noumGpiStep_fixedPt_iff_combinedNepv`, `noumAlgorithm1CommonBudget_eq`: concrete Euclidean $\ell_2$ `GPI-RS-NOUM` invariants, fixed-point NEPv characterization, and Algorithm 1 instantaneous rate conservation.
  - `noumP5Objective_ciInf_le_ldm`, `noumP5Objective_ciInf_lt_ldm`, `exists_nondegenerate_leo_noum_system`: RSMA dominance over `LDM-RM-NOUM` and end-to-end Ka-band $2 \times 2$ UPA multi-user LEO satellite system witness.

## Formalization Notes

- **Paper**: Jaehyup Seong, Juha Park, Dong-Hyun Jung, Jeonghun Park, and Wonjae Shin,
  *Rate-Splitting for Joint Unicast and Multicast Transmission in LEO Satellite Networks with
  Non-Uniform Traffic Demand*, `arXiv:2408.02872v1` (https://arxiv.org/abs/2408.02872).

This document records three minor algebraic/notational discrepancies encountered in the compiled
source (`arXiv.tex` in `arXiv:2408.02872v1`), together with their Lean 4 counterexamples and
reconciling theorems in `namespace Papers.arxiv_2408_02872`.

---

### 1. Azimuth $\sin\theta_k \leftrightarrow \cos\theta_k$ Convention Between Eqs. (10)–(11) and Eq. (12)

- **Compiled location**: Section II-A, Equations (10)–(11) (, ,
  `arXiv.tex` lines 600–621) versus Equation (12) (, `arXiv.tex`
  lines 625–631).
- **Description**: Equation (10) writes the uniform planar array (UPA) propagation distance
  difference as
  $$\Delta d_k^{[n_x,n_y]}(\theta_k, \varphi_k) =
    \sin\varphi_k \bigl\{(n_x - 1) d_x \sin\theta_k + (n_y - 1) d_y \cos\theta_k\bigr\},$$
  which under half-wavelength spacing $d_x = d_y = \lambda / 2$ gives the phase
  $(n_x - 1)\sin\theta_k + (n_y - 1)\cos\theta_k$ in Equation (11). Immediately afterwards,
  Equation (12) defines the Kronecker-product UPA steering vector
  $\mathbf{a}_k = \mathbf{a}_k^x \otimes \mathbf{a}_k^y$ with $\cos\theta_k$ on the $x$-axis
  subarray $\mathbf{a}_k^x$ and $\sin\theta_k$ on the $y$-axis subarray $\mathbf{a}_k^y$, yielding
  phase $(n_x - 1)\cos\theta_k + (n_y - 1)\sin\theta_k$. On rectangular UPAs ($N_{\sf t}^x \neq
  N_{\sf t}^y$), the two expressions do not coincide up to coordinate permutation.
- **Counterexample**: `Papers.arxiv_2408_02872.leoArrayResponse_ne_leoSteeringElem_rect_upa`
  (`Papers/arxiv_2408_02872/ChannelModel.lean`) shows that on a $3 \times 2$ half-wavelength UPA at
  $\theta = 0$ and $\varphi = \pi / 6$, the Kronecker-product response at antenna $(2, 0)$ equals
  $-1$, whereas Equation (11) never takes the value $-1$ at any $(n_x, n_y) \in \mathrm{Fin}\,3
  \times \mathrm{Fin}\,2$.
- **Reconciliation**: `Papers.arxiv_2408_02872.leoArrayResponse_eq_leoSteeringElem_compl_azimuth`
  (`Papers/arxiv_2408_02872/ChannelModel.lean`) proves that Equation (12) agrees identically with
  Equation (11) evaluated at the complementary azimuth angle $\frac{\pi}{2} - \theta_k$.

---

### 2. Omitted $j \neq k$ Filter in the First-Line Denominator of Equation (22)

- **Compiled location**: Section III-A, Equation (22) (, first displayed line,
  `arXiv.tex` line 842).
- **Description**: In rewriting the private rate $\bar{R}_{{\sf p}, k}$ from Equation (18) as a single ratio prior to introducing $\mathbf{A}_k^{\sf p}$ and
  $\mathbf{B}_k^{\sf p}$, the first line of Equation (22) writes
  $$\log_2\!\left(\frac{\sum_{j=1}^K \gamma_k |\mathbf{a}_k^{\sf H}\mathbf{f}_j|^2 + \sigma_n^2 / P}
    {\sum_{j=1}^K \gamma_k |\mathbf{a}_k^{\sf H}\mathbf{f}_j|^2 + \sigma_n^2 / P}\right),$$
  omitting the $j \neq k$ condition in the denominator sum so that numerator and denominator are
  equal and the logarithm vanishes identically. Both Equation (18) and the
  subsequent definition of $\mathbf{B}_k^{\sf p}$ in Equations (29)–(30) exclude
  $j = k$ in the denominator.
- **Counterexample**: `Papers.arxiv_2408_02872.noumPrivateRateBar_ne_unfiltered_ratio`
  (`Papers/arxiv_2408_02872/ProblemFormulation.lean`) exhibits a valid positive-power configuration
  for which $\bar{R}_{{\sf p}, 0} > 0$ while the unfiltered first-line ratio of Equation (22)
  evaluates to $0$.
- **Reconciliation**: `Papers.arxiv_2408_02872.noumRayleighPrivateRate_eq_noumPrivateRateBar`
  (`Papers/arxiv_2408_02872/ProblemFormulation.lean`) proves that the Rayleigh-quotient private rate
  $\log_2(\bar{\mathbf{f}}^{\sf H}\mathbf{A}_k^{\sf p}\bar{\mathbf{f}} /
  \bar{\mathbf{f}}^{\sf H}\mathbf{B}_k^{\sf p}\bar{\mathbf{f}})$ with $j \neq k$ in the denominator
  equals $\bar{R}_{{\sf p}, k}$ whenever $\|\bar{\mathbf{f}}\|^2 = 1$.

---

### 3. Ambient Matrix Dimension Annotation in Equation (50)

- **Compiled location**: Section III-B Step III, Equation (50) (, `arXiv.tex`
  lines 1447 and 1453).
- **Description**: Equation (50) writes
  $\mathbf{U}(\bar{\mathbf{f}}, \mathbf{v}) =
  \mathrm{blkdiag}(\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v}),
  \mathbf{E}(\bar{\mathbf{f}}, \mathbf{v})) \in \mathbb{C}^{N_{\sf t}(K+2) \times N_{\sf t}(K+2)}$
  and analogously for $\mathbf{W}(\bar{\mathbf{f}}, \mathbf{v})$. Since
  $\mathbf{A}(\bar{\mathbf{f}}, \mathbf{v}), \mathbf{B}(\bar{\mathbf{f}}, \mathbf{v}) \in
  \mathbb{C}^{N_{\sf t}(K+1) \times N_{\sf t}(K+1)}$ (Step I, line 1030) and
  $\mathbf{D}(\bar{\mathbf{f}}, \mathbf{v}), \mathbf{E}(\bar{\mathbf{f}}, \mathbf{v}) \in
  \mathbb{R}^{(K+1) \times (K+1)}$ (Step II, line 1271), the stacked block-diagonal matrices have
  dimension $N_{\sf t}(K + 1) + (K + 1) = (N_{\sf t} + 1)(K + 1)$, which equals $N_{\sf t}(K + 2)$
  if and only if $K + 1 = N_{\sf t}$.
- **Counterexample**: `Papers.arxiv_2408_02872.card_noumJointIdx_ne_paperDim_examples`
  (`Papers/arxiv_2408_02872/NepvKkt.lean`) verifies $(K + 1) N_{\sf t} + (K + 1) \neq N_{\sf t}(K + 2)$
  both for $(K, N_{\sf t}) = (2, 4)$ ($15 \neq 16$) and for the paper's default LEO benchmark
  $(K, N_{\sf t}) = (8, 36)$ ($333 \neq 360$).
- **Reconciliation**: `Papers.arxiv_2408_02872.card_noumJointIdx`,
  `Papers.arxiv_2408_02872.card_noumJointIdx_factored`, and
  `Papers.arxiv_2408_02872.card_noumJointIdx_eq_paperDim_iff` (`Papers/arxiv_2408_02872/NepvKkt.lean`)
  establish the exact dimension $(K + 1)(N_{\sf t} + 1)$ and the necessary and sufficient condition
  $K + 1 = N_{\sf t}$ for equality with $N_{\sf t}(K + 2)$.
