# Achievable Rate Optimization for Large Stacked Intelligent Metasurfaces Based on Statistical CSI

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Title**: *Achievable Rate Optimization for Large Stacked Intelligent Metasurfaces Based on Statistical CSI*
- **Author(s)**: Anastasios Papazafeiropoulos, Pandelis Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, Iakovos S. Venieris
- **Version Formalized**: `arXiv:2405.18920v1`

---

### 1. Proposition 2, Equation (18) (`LargeSIMRateDouble.tex:272`): Prefactor and Denominator Power

- **Location in `arXiv:2405.18920v1`**: Section IV.B, Proposition 2, Equation (18) (`LargeSIMRateDouble.tex:271-273`):
  $$\nabla_{\boldsymbol{\phi}_l} f(\boldsymbol{\phi}_l) = \frac{1}{\log_2(e)} \sum_{k=1}^K \frac{I_k \nabla_{\boldsymbol{\phi}_l} D_k - D_k \nabla_{\boldsymbol{\phi}_l} I_k}{(1 + \gamma_k) I_k}.$$
- **Description**:
  For $f(\boldsymbol{\phi}_l) = \sum_{k=1}^K \log_2(1 + \gamma_k)$ with $\gamma_k = D_k / I_k$ (Eq. (12a), `LargeSIMRateDouble.tex:205`), differentiating with respect to $\boldsymbol{\phi}_l^*$ via the chain and quotient rules yields
  $$\frac{\partial}{\partial \boldsymbol{\phi}_l^*} \log_2\!\left(1 + \frac{D_k}{I_k}\right) = \frac{1}{\ln 2} \cdot \frac{1}{1 + \gamma_k} \cdot \frac{I_k \nabla_{\boldsymbol{\phi}_l} D_k - D_k \nabla_{\boldsymbol{\phi}_l} I_k}{I_k^2} = \log_2(e) \, \frac{I_k \nabla_{\boldsymbol{\phi}_l} D_k - D_k \nabla_{\boldsymbol{\phi}_l} I_k}{(1 + \gamma_k) I_k^2}.$$
  In printed Equation (18):
  1. The logarithmic conversion factor is written as $\frac{1}{\log_2(e)} = \ln 2$ rather than $\log_2(e) = \frac{1}{\ln 2}$.
  2. The denominator of the $k$-th summand is written as $(1 + \gamma_k) I_k$ rather than $(1 + \gamma_k) I_k^2 = (I_k + D_k) I_k$.
  Note that Equations (19) and (20) for $\nabla_{\boldsymbol{\phi}_l} D_k$ and $\nabla_{\boldsymbol{\phi}_l} I_k$ and their derivations in Appendix A (Equations (32)–(37), `LargeSIMRateDouble.tex:408-433`) are exact as printed (under the symmetry $\mathbf{R}^{\mathsf{T}} = \mathbf{R}$ of the spatial correlation matrix $\mathbf{R}_{\mathrm{SIM}}$ in Equation (4)).
- **Formal Counterexample**:
  `Papers.arxiv_2405_18920.counterexample_printedGrad11_ne_exact` in `Papers/arxiv_2405_18920/SimGradient.lean` constructs a non-degenerate single-user, single-layer system ($K = N = L = 1$, $p_1 = 1/4$, $\beta_1 = 3$, $\kappa_1 = 2$, $\sigma_1 = 1/2$, $h_{1,\mathrm{LoS}} = 1$, $\mathbf{R} = \mathbf{G} = \mathbf{A}_1 = \mathbf{C}_1 = \mathbf{I}_1$, $w_1^1 = 1$) with $D_1 = 1/2$, $I_1 = 1/2$, $\gamma_1 = 1$, $\nabla_{\boldsymbol{\phi}_1} D_1 = 1/2$, and $\nabla_{\boldsymbol{\phi}_1} I_1 = 1/4$, proving that `printedGradObjective` ($\frac{1}{6 \log_2(e)}$) does not equal `exactGradObjective` ($\frac{\log_2(e)}{3}$).
- **Formalized statement**:
  `Papers.arxiv_2405_18920.proposition_gradient_exact` and `Papers.arxiv_2405_18920.exactGradObjective_eq_printedGradObjective_scaled` in `Papers/arxiv_2405_18920/SimGradient.lean`.

---

### 2. Section IV.C, Equations (22)–(23) Coefficient Definitions (`LargeSIMRateDouble.tex:300-307`): Un-canceled $\beta_k / (1 + \kappa_k)$ Factor in $c_k, c_i$

- **Location in `arXiv:2405.18920v1`**: Section IV.C, Equations (22)–(23) (`LargeSIMRateDouble.tex:300-307`):
  $$\gamma_k = \frac{p_k q_k}{\mathbf{c}^{\mathsf{T}} \mathbf{p} + u_k^2},$$
  with
  $$q_k = \kappa_k |\mathbf{h}_{k,\mathrm{LoS}}^{\mathsf{H}} \mathbf{G} \mathbf{w}_k^1|^2, \quad c_k = \beta_k \frac{1}{1+\kappa_k} \mathrm{tr}(\mathbf{G} \mathbf{w}_k^1 (\mathbf{w}_k^1)^{\mathsf{H}} \mathbf{G}^{\mathsf{H}} \mathbf{R}), \quad t_k^2 = \frac{\sigma_k^2 (1 + \kappa_k)}{\beta_k},$$
  $$c_i = \beta_k \frac{1}{1+\kappa_k} \mathrm{tr}(\mathbf{G} \mathbf{w}_i^1 (\mathbf{w}_i^1)^{\mathsf{H}} \mathbf{G}^{\mathsf{H}} \mathbf{R}) + \beta_k \frac{\kappa_k}{1+\kappa_k} \mathbf{h}_{k,\mathrm{LoS}}^{\mathsf{H}} \mathbf{G} \mathbf{w}_i^1 (\mathbf{w}_i^1)^{\mathsf{H}} \mathbf{G}^{\mathsf{H}} \mathbf{h}_{k,\mathrm{LoS}}, \quad \forall i \ne k.$$
- **Description**:
  In Proposition 1, Equation (8) (`LargeSIMRateDouble.tex:178`), the common factor $\frac{\beta_k}{1 + \kappa_k}$ from Equations (9) and (11) has already been divided out of both numerator and denominator, yielding signal coefficient $q_k = \kappa_k |\mathbf{h}_{k,\mathrm{LoS}}^{\mathsf{H}} \mathbf{G} \mathbf{w}_k^1|^2$ and normalized noise variance $u_k^2 = t_k^2 = \frac{\sigma_k^2 (1 + \kappa_k)}{\beta_k}$. In Equation (23) (`LargeSIMRateDouble.tex:304-306`), the definitions of $q_k$ and $t_k^2$ use this normalized form, whereas the definitions of $c_k$ and $c_i$ ($i \ne k$) retain the pre-cancellation factor $\frac{\beta_k}{1 + \kappa_k}$ from Equation (11). (In addition, the noise term is denoted $u_k^2$ in `:300,313,317,322` and $t_k^2$ in `:305`.)
- **Formal Counterexample**:
  `Papers.arxiv_2405_18920.counterexample_printedInterferenceCoeff_sinr_ne` in `Papers/arxiv_2405_18920/PowerOptimization.lean` shows that for $K = N = L = 1$ with $p_1 = \beta_1 = \kappa_1 = \sigma_1 = 1$ (so $\frac{\beta_1}{1 + \kappa_1} = \frac{1}{2} \ne 1$), $h_{1,\mathrm{LoS}} = 1$, $\mathbf{R} = \mathbf{R}_{\mathrm{SIM}} = \mathbf{I}_1$, $\mathbf{G} = \mathbf{I}_1$, and $w_1^1 = 1$, substituting `printedPowerInterferenceCoeff` into Equation (22) gives $\frac{2}{5}$, whereas Proposition 1 Equation (8) (`closedFormSINR`) gives $\frac{1}{3}$.
- **Formalized statement**:
  `Papers.arxiv_2405_18920.closedFormSINR_eq_linearFractionalSINR` and `Papers.arxiv_2405_18920.printedPowerInterferenceCoeff_eq_of_beta_eq` in `Papers/arxiv_2405_18920/PowerOptimization.lean`.

---

### 3. Section IV.C, Equation (28) (`LargeSIMRateDouble.tex:334`): Subscript Convention and Componentwise Clipping vs. Sum-Power Constraint

- **Location in `arXiv:2405.18920v1`**: Section IV.C, Equation (28) (`LargeSIMRateDouble.tex:332-335`):
  $$p_i = \min\left(P_{\mathrm{T}}, \frac{q_k d_k^2 v_k^2}{\left(q_k d_k v_k^2 + \sum_{i=1}^K d_i v_i^2 c_i\right)^2}\right).$$
- **Description**:
  1. The left-hand side writes $p_i$ while the right-hand side has free user index $k$ and bound summation index $i$, and $c_i$ inside $\sum_{i=1}^K d_i v_i^2 c_i$ stands for the cross-interference coupling coefficient $c_{i,k}$ from stream $k$ to user $i$.
  2. The fraction $\frac{q_k d_k^2 v_k^2}{(q_k d_k v_k^2 + \sum_{i=1}^K d_i v_i^2 c_{i,k})^2}$ is the exact unconstrained coordinate minimizer of the WMMSE objective $\sum_{i=1}^K (d_i e_i(\mathbf{p}, v_i) - \ln d_i)$ with respect to $p_k \ge 0$ (`unconstrainedPowerUpdate_minimizes_wmmse`). However, clipping each coordinate individually by $\min(P_{\mathrm{T}}, \cdot)$ guarantees only $0 \le p_k \le P_{\mathrm{T}}$ per user rather than the joint sum-power budget $\sum_{k=1}^K p_k \le P_{\mathrm{T}}$ of Problem $(\mathcal{P}2.1)$ (Equation (27), `LargeSIMRateDouble.tex:327-329`) when $K \ge 2$ and the unconstrained updates sum to more than $P_{\mathrm{T}}$.
- **Formal Counterexample**:
  `Papers.arxiv_2405_18920.counterexample_closedFormPowerUpdate_sum_gt_totalPower` in `Papers/arxiv_2405_18920/PowerOptimization.lean` constructs a genuine-SIM $K = 2, N = 2, L = 1$ system with $P_{\mathrm{T}} = 1$, non-diagonal positive-semidefinite correlation matrix $\mathbf{R}_{\mathrm{SIM}}$ ($\lambda = 1$, $d_{\mathrm{H}} = d_{\mathrm{V}} = 1/4$, $[\mathbf{R}]_{0,1} = \mathrm{sinc}(1/2) \ne 0$), $\mathbf{G} = \mathbf{I}_2$, $\mathbf{w}_k^1 = \mathbf{h}_{k,\mathrm{LoS}} = \mathbf{e}_k$, $\beta_k = \kappa_k = \sigma_k = 1$, feasible initial powers $\mathbf{p}_0 = (1/2, 1/2)$ (`IsFeasiblePowerEq p₀ 1`), and exact WMMSE-optimal iterates $v_k^\star(\mathbf{p}_0) = \frac{\sqrt{1/2}}{7/2}$ ($(v_k^\star)^2 = \frac{2}{49}$) and $d_k^\star(\mathbf{p}_0) = \frac{7}{6}$ from Equations (26)–(27). The unconstrained update is $p_k^{\mathrm{unc}} = \frac{49}{18} > 1$, so Equation (28) assigns $p_1 = p_2 = \min(1, 49/18) = 1$, giving $\sum_{k=1}^2 p_k = 2 > 1 = P_{\mathrm{T}}$.
- **Formalized statement**:
  `Papers.arxiv_2405_18920.wmmse_sum_decomp_in_sqrt_p`, `Papers.arxiv_2405_18920.unconstrainedPowerUpdate_minimizes_wmmse`, `Papers.arxiv_2405_18920.lagrangePowerUpdate_minimizes_wmmse_of_kkt`, `Papers.arxiv_2405_18920.exists_lagrangePowerUpdate_optimal`, and `Papers.arxiv_2405_18920.closedFormPowerUpdate_k_one_minimizes_wmmse` in `Papers/arxiv_2405_18920/PowerOptimization.lean`.

## Source & Attribution

- **Title**: *Achievable Rate Optimization for Large Stacked Intelligent Metasurfaces Based on Statistical CSI*
- **Author(s)**: Anastasios Papazafeiropoulos, Pandelis Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, Iakovos S. Venieris
- **Copyright**: Copyright © 2024 Anastasios Papazafeiropoulos, Pandelis Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, Iakovos S. Venieris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.18920 (`arXiv:2405.18920v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview and Formalization Scope

This directory contains a Lean 4 formalization of `arXiv:2405.18920v1` inside `namespace Papers.arxiv_2405_18920`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper investigates downlink multiuser wave-domain beamforming through an $L$-layer stacked intelligent metasurface (SIM) with $N$ meta-atoms per layer, communicating from an $N_t$-antenna base station (BS) to $K$ single-antenna user equipments (UEs) over spatially correlated Rician fading channels. Using the Use-and-then-Forget (UatF) bounding technique, the authors derive a closed-form achievable downlink signal-to-interference-plus-noise ratio (SINR) depending only on statistical channel state information (CSI), and formulate an alternating optimization (AO) scheme combining projected gradient ascent (PGA) for the unit-modulus metasurface phase shifts with a weighted minimum mean square error (WMMSE) reformulation for the transmit powers.

Every formalizable definition, physical geometry equation, optimization problem, proposition, and proof in Sections II–V and Appendix A (`LargeSIMRateDouble.tex:112–430`, compiled Equations (1)–(37)) of `arXiv:2405.18920v1` is formalized on `Mathlib`, `TauCeti`, and `PaperLib` complex matrix, Euclidean space, calculus, and probability-measure carriers. The multi-layer SIM transmission architecture illustrated in Figure 1 (`SIM_Tassos.pdf`, `LargeSIMRateDouble.tex:103`) corresponds to `simMatrix` and Equations (1)–(2); the empirical Monte Carlo simulation plots in Section V (Figures 2–4, `Graph2.pdf`–`Graph4.pdf`) are numerical plots rather than mathematical theorems, while all analytical geometry, correlation, and path-loss formulas introduced in Section V (Equations (29)–(31)) are formalized in `SystemModel.lean`.

---

## Module Structure

| Module | Paper Section(s) | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2405_18920/SystemModel.lean` | Section II, Section V | Unit-modulus phase shifts $\phi_n^l = e^{j\theta_n^l}$ (`phaseCoeff`, `IsUnitModulusVec`, `IsUnitModulusSIM`), diagonal layer matrices $\mathbf{\Phi}_l$ (`layerPhaseMatrix`), Rayleigh-Sommerfeld diffraction matrix $\mathbf{W}^l$ (Eq. (1)), multi-layer SIM transfer matrix $\mathbf{G} = \mathbf{\Phi}_L \mathbf{W}^L \cdots \mathbf{\Phi}_2 \mathbf{W}^2 \mathbf{\Phi}_1$ (`simMatrix`, Eq. (2)), layer factorization $\mathbf{G} = \mathbf{A}_l \mathbf{\Phi}_l \mathbf{C}_l$, correlated Rician channel $\mathbf{h}_k$ (`ricianChannel`, Eq. (3)), meta-atom grid coordinates $\mathbf{u}_n$ (`metaAtomPosition`), and Section V inter-layer/antenna distances and path loss (Eqs. (29)–(31)). |
| `Papers/arxiv_2405_18920/SpatialCorrelation.lean` | Section II (`\label{System}`, Eqs. (3)–(4)) | Three-dimensional normalized sinc spatial correlation matrix $\mathbf{R}_{\mathrm{SIM}}$ (`sinc3DMatrix`, `sinc3DMatrixC`, `simCorrelationMatrix`, `simCorrelationMatrixC`, Eq. (4)), sphere integral representation, unconditional positive semidefiniteness (`posSemidef_simCorrelationMatrixC`), proper complex Gaussian channel law $\mathbf{h}_{k,\mathrm{NLoS}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R})$, and affine Rician law `hasLaw_ricianChannel_properComplexGaussian`. |
| `Papers/arxiv_2405_18920/DownlinkSINR.lean` | Section III (`\label{PerformanceAnalysis}`, Eqs. (5)–(11)) | Downlink received signal $y_k$ (`downlinkReceivedSignal`, Eq. (5)), sum spectral efficiency $\mathrm{SE} = \sum_{k=1}^K \log_2(1 + \gamma_k)$ (`sumSpectralEfficiency`, Eq. (6)), Use-and-then-Forget (UatF) SINR (`uatfSINR`, Eq. (7)), vector-trace identity $\mathbf{x}^{\mathsf{H}}\mathbf{y} = \mathrm{tr}(\mathbf{y}\mathbf{x}^{\mathsf{H}})$, moment identities Eqs. (9)–(11), power budget predicates `IsFeasiblePowerEq` / `IsFeasiblePowerLe`, **Proposition 1** (`proposition_DLSINR`, Eq. (8)), and intended-domain non-vacuity witness `intendedDomain_proposition_DLSINR_witness`. |
| `Papers/arxiv_2405_18920/SimGradient.lean` | Section IV.B (`\label{propositionGradient}`, Eqs. (18)–(20)), Appendix A (`\label{proposition1}`, Eqs. (32)–(37)) | Joint and single-layer objectives (`jointObjective` Eq. (12a), `layerObjective` Eq. (13a)), closed-form Wirtinger gradients `gradSinrNumerator` (Eq. (19)), `gradSinrDenominator` (Eq. (20)), `printedGradObjective` (Eq. (18)), and `exactGradObjective`, **Appendix A** trace-differential proofs (`differential_sinrNumerator_conj_term`, `differential_traceTerm_conj_term`, `differential_sinrDenominator_conj_term`, Eqs. (32)–(37)), Fréchet/`TauCeti.conjWirtingerDeriv` bridges, global $C^2$ smoothness (`contDiff_layerObjective`), **Proposition 2** (`proposition_gradient_exact`), and Eq. (18) formalization note counterexample `counterexample_printedGrad11_ne_exact`. |
| `Papers/arxiv_2405_18920/SimOptimization.lean` | Section IV.A–B (`\label{PSConfig}`, Eqs. (12a)–(17)) | Joint problem $(\mathcal{P})$ (`IsFeasibleJointConfig`, Eqs. (12a)–(12f)), non-convexity (`not_convex_isUnitModulusVec`), AO monotonicity and convergence (`ao_step_monotone`, `ao_sequence_monotone`, `ao_sequence_tendsto`), SIM phase subproblem $(\mathcal{P}1)$ (Eqs. (13a)–(13d)), unit-modulus projection $P_{\Phi_l}$ (`unitModulusProj`, `unitModulusProj_minimizes_normSq`, Eq. (14)), projected gradient step (`pgaStep`, Eq. (15)), quadratic surrogate (`quadraticApprox`, Eq. (17)), and Armijo-Goldstein backtracking termination and ascent (`ArmijoCondition`, Eq. (16), `exists_armijoCondition_layerObjective`, `exists_armijo_pga_ascent_layerObjective`). |
| `Papers/arxiv_2405_18920/PowerOptimization.lean` | Section IV.C (Eqs. (21a)–(28)) | Power subproblem $(\mathcal{P}2)$ (Eqs. (21a)–(21b)), linear-fractional SINR $\gamma_k = p_k q_k / (\mathbf{c}_k^{\mathsf{T}} \mathbf{p} + u_k^2)$ (Eqs. (22)–(23)) and equivalence to Proposition 1 (`closedFormSINR_eq_linearFractionalSINR`), Yates interference bridge (`simNormalizedInterference`), equality-vs-inequality power budget equivalence (`sumSE_max_powerEq_iff_powerLe`), equivalent SISO channel and stochastic/algebraic MSE (Eqs. (24)–(25), `integral_normSq_sisoEstimate_sub`), optimal MMSE receiver $v_k^\star$ (Eq. (26), `sisoMSE_optimalReceiverCoeff`), WMMSE problem $(\mathcal{P}2.1)$ (Eq. (27)) and exact sum-SE equivalence (`wmmse_min_iff_sumSE_max`, `wmmse_min_powerLe_iff_sumSE_max_powerEq`, `printedWmmse_min_powerLe_iff_sumSE_max_powerEq`), closed-form power update (Eq. (28)), KKT Lagrange multiplier existence (`exists_lagrangePowerUpdate_optimal`), $K = 1$ optimality (`closedFormPowerUpdate_k_one_minimizes_wmmse`), and Eqs. (23)/(28) formalization notes counterexamples. |
| `Papers/arxiv_2405_18920.lean` | All | Top-level umbrella module re-exporting all six submodules. |

---

## Key Formalized Results

- **SIM Layer Factorization (`simMatrix_eq_upper_mul_phase_mul_lower`, `simMatrix_update_layer`)**:
  For every layer $l \in \{1, \dots, L\}$, the total SIM transfer matrix decomposes as $\mathbf{G} = \mathbf{A}_l \mathbf{\Phi}_l \mathbf{C}_l$, where $\mathbf{A}_l$ and $\mathbf{C}_l$ are invariant under updates to layer $l$'s phase vector $\boldsymbol{\phi}^l$.
- **Positive Semidefiniteness of $\mathbf{R}_{\mathrm{SIM}}$ and Rician Law (`posSemidef_simCorrelationMatrixC`, `hasLaw_ricianChannel_properComplexGaussian`)**:
  Represents the 3D isotropic sinc correlation matrix in Equation (4) via integration over the unit sphere $S^2 \subset \mathbb{R}^3$, proving $\mathbf{R}_{\mathrm{SIM}} \succeq \mathbf{0}$ unconditionally and establishing the proper complex Gaussian distribution of the correlated Rician channel $\mathbf{h}_k$ in Equation (3).
- **Proposition 1 (`proposition_DLSINR`)**:
  Under the correlated Rician fading model $\mathbf{h}_k = \sqrt{\beta_k}\left(\sqrt{\frac{\kappa_k}{1+\kappa_k}} \mathbf{h}_{k,\mathrm{LoS}} + \sqrt{\frac{1}{1+\kappa_k}} \mathbf{h}_{k,\mathrm{NLoS}}\right)$ with $\mathbf{h}_{k,\mathrm{NLoS}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R})$ (together with `_of_moments` under zero-mean and covariance hypotheses), the UatF downlink SINR in Equation (7) equals the closed-form statistical-CSI expression $\gamma_k = D_k / I_k$ in Equation (8).
- **Proposition 2, Appendix A, and Armijo PGA Ascent (`proposition_gradient_exact`, `exists_armijo_pga_ascent_layerObjective`)**:
  Establishes the trace-differential identities of Appendix A (Equations (32)–(37)), the closed-form conjugate-Wirtinger gradients $\nabla_{\boldsymbol{\phi}_l} D_k$ (Equation (19)) and $\nabla_{\boldsymbol{\phi}_l} I_k$ (Equation (20)) under $\mathbf{R}^{\mathsf{T}} = \mathbf{R}$, the exact directional derivative and global $C^2$ smoothness of $f(\boldsymbol{\phi}_l)$, and termination/ascent of Armijo-Goldstein backtracking line search (Equations (14)–(17)).
- **MMSE Receiver, WMMSE Equivalence, and Power Update (`sisoMSE_optimalReceiverCoeff`, `wmmse_min_powerLe_iff_sumSE_max_powerEq`, `exists_lagrangePowerUpdate_optimal`, `closedFormPowerUpdate_k_one_minimizes_wmmse`)**:
  Derives the SISO MSE (Equation (25)) stochastically from Equation (24), proves that $v_k^\star$ in Equation (26) achieves $e_k(\mathbf{p}, v_k^\star) = (1 + \gamma_k(\mathbf{p}))^{-1}$, establishes full equivalence between equality-constrained $(\mathcal{P}2)$ (Equations (21a)–(21b)) and WMMSE problem $(\mathcal{P}2.1)$ (Equation (27), both with and without the prefactor $K > 0$), proves existence of an optimal KKT Lagrange multiplier for the fixed-$(\mathbf{v}, \mathbf{d})$ subproblem, and characterizes single-user optimality vs. multi-user sum-power clipping in Equation (28).

---

## Formalization Notes on Printed Typography

- **`LargeSIMRateDouble.tex:103` (Figure 1, `SIM_Tassos.pdf`)**: The bottom diagram label reads `"Wave-based decoding"` inside a downlink wave-based precoding schematic from BS to SIM to $K$ UEs; mathematically the downlink channel and precoding match Equations (1)–(5).
- **`LargeSIMRateDouble.tex:148`**: Prints $\mathbf{h}_{k,\mathrm{NLoS}} \in \mathbb{C}^{N \times 1}$ twice in the prose explaining Equation (3), where the first occurrence denotes the LoS component $\mathbf{h}_{k,\mathrm{LoS}}$ (`h_LoS` in `ricianChannel`).
- **`LargeSIMRateDouble.tex:159–161`**: Describes $x_i$ and $p_i$ as corresponding to "the $k$-th UE" (meaning UE $i$; formalized with index $i$ in `downlinkReceivedSignal` and `sumSpectralEfficiency`).
- **`LargeSIMRateDouble.tex:300–327`**: The normalized noise variance is denoted $u_k^2$ in Equations (22), (25), and (27) (`:300,313,317,322`) and $t_k^2$ in `:305`; `:315` omits the expectation symbol $\mathbb{E}$ in $e_k(\mathbf{p}, v_k) = [|\hat{s}_k - s_k|^2]$; Equation (25) (`:317`) prints $v_{kg}^2$ instead of $|v_k|^2$ (or $v_k^2$ for real $v_k$, both formalized as `sisoMSEC` and `sisoMSE`); and Equation (27) (`:327`) writes $d_k \ge 0$ in the subscript where $\ln(d_k)$ requires $d_k > 0$, while omitting parentheses around $d_k e_k(\mathbf{p}, v_k) - \ln(d_k)$ (both `wmmseObjective` and `printedWmmseObjective` with $K$ are formalized).
- **`LargeSIMRateDouble.tex:357,366`**: Equation (30) (`:357`) and the free-space path-loss formula $C_0 = (\lambda_2 / 4\pi \hat{d})$ below Equation (31) (`:366`) print $\lambda_2$ for $\lambda^2$ (`firstLayerAntennaDist` implements $\lambda^2 / 4$, and `pathLossGain` takes $C_0$ as a parameter).

---
