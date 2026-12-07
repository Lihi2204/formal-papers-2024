# Formalization of `arXiv:2407.09901`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Stochastic generalized Kolmogorov systems with small diffusion: II. Explicit approximations for periodic solutions in distribution*
- **Author(s)**: Baoquan Zhou, Hao Wang, Tianxu Wang, Daqing Jiang
- **Copyright**: Copyright © 2024 Baoquan Zhou, Hao Wang, Tianxu Wang, Daqing Jiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.09901 (`arXiv:2407.09901v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: AI-generated mathematical formalization adapted from the source preprint; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every compiled mathematical definition, lemma, proposition, theorem, corollary, analytical remark, and example in `SPSD_approximation_II.tex` (`arXiv:2407.09901`), organized in `Papers/arxiv_2407_09901/*.lean` inside `namespace Papers.arxiv_2407_09901`.

- **Axioms**: Every declaration in `Papers/arxiv_2407_09901/` and its reusable library prerequisite `PaperLib/Optimization/Control/DiscreteLyapunov/SpectralSolvability.lean` is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.
- **Canonical carriers**: Built directly on `Mathlib`, `TauCeti`, and `PaperLib` carriers, including `Matrix`, `TauCeti.dysonSeriesLeft`, `Matrix.steinSeries`, `Matrix.infiniteControllabilityGramian`, `IsMultiLocalItoProcess`, `TauCeti.Probability.multivariateGaussian`, `TauCeti.Probability.multivariateGaussianPDF`, `TauCeti.Probability.multivariateLogNormalMeasure`, and `TauCeti.Probability.multivariateLogNormalPDF`.
- **Non-vacuity witnesses**: Both `PNOAAssumptionOn` (`logisticOU_pnoaAssumptionOn` and `logisticOU_ex51_cases` in `LogisticOU.lean` / `LogisticOUCov.lean`) and `PLNAAssumption` (`plnaEx_plnaAssumption`, `plnaEx_gramian_posDef`, and `plnaEx_cor4_1_logNormal_hasPDF` in `PLNAExample.lean`, an explicit `n = 2, N = 1` coupled degenerate-diffusion system) are jointly inhabited on non-degenerate systems.
- **Source discrepancies**: Nine local, repairable discrepancies in the compiled source are formally resolved with explicit counterexamples and sharp repairs in `Papers/arxiv_2407_09901/Errata.lean` and documented in [Formalization Notes](#formalization-notes). All downstream theorems are proved using the repaired formulations.
- **Figures & empirical simulation scope**: The compiled TeX references an informal roadmap diagram (`fig111_Bridges`, not bundled in source) and empirical Milstein/Monte Carlo simulation plots and tables (`fig_Logistic1.eps`--`fig_Logistic4.eps`, Tables 2--3 in Example 5.1; not bundled in source). All analytical formulas, Monte Carlo estimator definitions and properties (Remark 5), positive-definiteness proofs for Cases `(I)`--`(IV)`, and 5-decimal-place rational verifications of $\Sigma_\epsilon^c(0)$ for Cases `(I)` and `(II)` are formally proved; external random-number simulations and Kolmogorov--Smirnov empirical p-values are empirical numerics outside deductive formalization.

## Module Map

### Reusable Library Prerequisite (`PaperLib/`)

| Module | Contents |
|---|---|
| `PaperLib/Optimization/Control/DiscreteLyapunov/SpectralSolvability.lean` | Barraud's spectral solvability criterion for discrete-time Lyapunov/Stein equations (`B - A^\top B A = C` and `B - A B A^\top = C`), symmetry equivalence, Schur implication, and sharpness witnesses. |

### Paper Modules (`Papers/arxiv_2407_09901/`)

| Module | Source Coverage (`SPSD_approximation_II.tex`) |
|---|---|
| `Defs.lean` | Kolmogorov SDE `(1.2)`, periodicity in distribution, spatial Jacobians, deterministic periodic orbits, Assumption 2.1, Assumption 2.2, and log-transformed coefficients `(2.4)`. |
| `StandardEquations.lean` | Definitions 2.1--2.4 (`L209`--`L245`), Lemma 2.1, Proposition 2.1, and Proposition 2.2, including Appendix A proofs. |
| `EliminationMatrices.lean` | Coordinate-to-first permutation $J$, pivot-shift permutation $P$, Gaussian elimination matrix $Q$, and block-padding embeddings. |
| `EliminationStepper.lean` | Gaussian-like elimination recursion `(3.14)`--`(3.15)`, valid pivot chains (`IsElimPivotChain`), canonical stopping index, and block-upper-triangular / upper CM--Hessenberg reduction `(3.23)`. |
| `EliminationLyapunov.lean` | Elementary discrete Lyapunov solutions `(3.28)`--`(3.30)`, product history vectors, telescoping identities, and weighted spectral quadratic lower bounds. |
| `PeriodicCovariance.lean` | Fundamental matrices $\boldsymbol{\Phi}_C(t)$ and $\boldsymbol{\Phi}_C^{-1}(t)$, diffusion Gramians, periodic covariances `(3.7)`--`(3.10)`, orthogonal spectral diagonalization `(3.1)`/`(4.3)`, and autonomous Lyapunov bridges. |
| `LinearPeriodicSDE.lean` | Explicit variation-of-constants solution of linearized periodic SDEs, Gaussian laws, periodicity in distribution, and multivariate Gaussian Lebesgue densities. |
| `PNOA.lean` | Section 3 (PNOA): deviation SDE `(3.2)`, Theorem 3.1, Remark 2, Proposition 3.1, Remark 3, Theorem 3.2, Corollary 3.1, and Remark 4. |
| `PLNA.lean` | Section 4 (PLNA): log-Itô formula `(4.1)`, Theorem 4.1, Theorem 4.2, Proposition 4.1, and Corollary 4.1. |
| `PLNAExample.lean` | Joint non-vacuity witness (`n = 2, N = 1` coupled Kolmogorov system with rank-1 degenerate diffusion) instantiating `PLNAAssumption`, `PLNASpectralData`, `cor4_1`, and `cor4_1_logNormal_hasPDF`. |
| `LogisticOU.lean` | Section 5 (Part 1): deterministic logistic model `(5.1)`, white-noise `(5.2)` vs. Ornstein--Uhlenbeck `(5.3)` growth process, coupled Logistic--OU system `(5.4)`, explicit fundamental matrices (`m_0 \neq \overline{r}` and `m_0 = \overline{r}`), Assumption 2.1 satisfaction, and Remark 6. |
| `LogisticOUCov.lean` | Section 5 (Part 2): harmonic perturbation `\sigma(t)`, time-varying `\nabla_0(t)`, explicit covariances `(5.5)`--`(5.7)`, Remark 1, realization `(\otimes-1)`, Remark 5, `m_0 = \overline{r}` positive definiteness, and Example 5.1 (Cases `(I)`--`(IV)` and 5-digit bounds). |
| `Errata.lean` | Formal counterexamples and sharp repairs for all nine compiled source discrepancies listed in [Formalization Notes](#formalization-notes). |

## Source-to-Lean Theorem Correspondence

| Paper Item (`SPSD_approximation_II.tex`) | Lean Declaration(s) (`Papers.arxiv_2407_09901.*`) |
|---|---|
| Definition 2.1 (`L209`) | `IsStandardL0Eq` |
| Definition 2.2 (`L212`) | `standardCM`, `IsStandardCM` |
| Definition 2.3 (`L222`) | `IsUpperCMHessenberg` |
| Definition 2.4 (`L225`) | `charpolySubCoeff`, `contractionRelatedMatrix` |
| Lemma 2.1 (`L247`) | `lemma2_1_barraud_general`, `lemma2_1_barraud_symm` |
| Proposition 2.1 (`L250`) | `symmToeplitz`, `prop2_1_standardL0` |
| Proposition 2.2 (`L272`) | `upperCMTransform`, `prop2_2_upperCMHessenberg` |
| Assumption 2.1 (`L279`) | `PNOAAssumptionOn`, `PNOAAssumption` |
| Assumption 2.2 (`L288`) | `PLNAAssumption` |
| Remark 1 (`L299`) | `rem1_logisticOU_degenerate_diffusion` |
| Theorem 3.1 (`L327`) | `thm3_1_initCov_solves_lyapunov`, `thm3_1_cov_periodic`, `thm3_1_quad_lower_bound`, `thm3_1_linearized_sps`, `thm3_1_exists_linearized_sps` |
| Remark 2 (`L674`) | `rem3_2_initCov_eq_steinSeries`, `rem3_2_cov_quad_ge`, `rem3_2_posDef_iff_ker_zero` |
| Proposition 3.1 (`L700`) | `prop3_1_autonomous` |
| Remark 3 (`L755`) | `rem3_3_stationary` |
| Theorem 3.2 (`L773`) | `thm3_2_auxCov_solves_lyapunov`, `thm3_2_mod_quad_lower_bound` |
| Corollary 3.1 (`L832`) | `cor3_1_posDef_of_conditions` |
| Remark 4 (`L857`) | `rem3_4_periodic_linear_diffusion` |
| Theorem 4.1 (`L907`) | `plna_log_ito_formula`, `thm4_1_initCov_solves_lyapunov`, `thm4_1_cov_periodic`, `thm4_1_quad_lower_bound`, `thm4_1_logNormal_sps`, `thm4_1_exists_logNormal_sps` |
| Theorem 4.2 (`L1020`) | `thm4_2_aux_domination`, `thm4_2_quad_lower_bound` |
| Proposition 4.1 (`L1062`) | `prop4_1_autonomous` |
| Corollary 4.1 (`L1071`) | `cor4_1_of_thm4_1`, `cor4_1_of_thm4_2`, `cor4_1`, `cor4_1_logNormal_hasPDF` |
| Section 5 `(5.1)`--`(5.4)` (`L1081`--`L1132`) | `hasDerivAt_inv_logistic`, `hasLaw_whiteNoiseTimeAvg`, `hasLaw_ouGrowthProcess`, `ouAvgVar_isBigO`, `logisticOUFundMat_eq`, `logisticOUFundMatEqual_eq`, `logisticOU_pnoaAssumptionOn` |
| Section 5 `(5.5)`--`(5.7)` & `(\otimes-1)` (`L1133`--`L1193`) | `logisticOUNabla0_eq_diffusionGramian`, `logisticOUInitCov_solves_lyapunov`, `logisticOUInitCov_eq_pnoaInitCov`, `logisticOUInitCov_posDef`, `logisticOUCov_eq_pnoaCov`, `logisticOUCov_periodic`, `logisticOUCov_posDef`, `logisticOU_linearized_sps` |
| Remark 5 (`L1195`) | `mcSampleMean`, `mcSampleCovMatrix`, `mcMeanAvgRelError`, `mcCovAvgRelError`, `posSemidef_mcSampleCovMatrix`, `mcSampleCovMatrix_cauchy_schwarz`, `mcMeanAvgRelError_eq_zero_iff`, `mcCovAvgRelError_eq_zero_iff` |
| Example 5.1 (`L1226`) | `logisticOU_ex51_cases`, `logisticOU_ex51_caseI_bounds`, `logisticOU_ex51_caseII_bounds` |
| Remark 6 (`L1317`) | `rem5_2_inv_sde`, `rem5_2_reciprocal_not_affine`, `logisticOUFundMatEqual_eq`, `logisticOU_equal_rate_posDef` |

## Verification

Build and check the entire paper target and its `PaperLib` prerequisite via:

```bash
lake build --no-ansi -q
lake build --no-ansi -q \
  'PaperLib.Optimization.Control.DiscreteLyapunov.SpectralSolvability'
lake exe runLinter --no-build \
  'Papers.arxiv_2407_09901.Defs' \
  'Papers.arxiv_2407_09901.StandardEquations' \
  'Papers.arxiv_2407_09901.EliminationMatrices' \
  'Papers.arxiv_2407_09901.EliminationStepper' \
  'Papers.arxiv_2407_09901.EliminationLyapunov' \
  'Papers.arxiv_2407_09901.PeriodicCovariance' \
  'Papers.arxiv_2407_09901.LinearPeriodicSDE' \
  'Papers.arxiv_2407_09901.PNOA' \
  'Papers.arxiv_2407_09901.PLNA' \
  'Papers.arxiv_2407_09901.PLNAExample' \
  'Papers.arxiv_2407_09901.LogisticOU' \
  'Papers.arxiv_2407_09901.LogisticOUCov' \
  'Papers.arxiv_2407_09901.Errata' \
  'PaperLib.Optimization.Control.DiscreteLyapunov.SpectralSolvability'
lake exe module-system 'Papers.arxiv_2407_09901'
lake exe axioms --module 'Papers.arxiv_2407_09901.LogisticOUCov'
lake exe axioms --module 'Papers.arxiv_2407_09901.PLNAExample'
lake exe axioms --module 'Papers.arxiv_2407_09901.Errata'
lake exe axioms --module 'PaperLib.Optimization.Control.DiscreteLyapunov.SpectralSolvability'
```

## Formalization Notes

Source file: `SPSD_approximation_II.tex` (`arXiv:2407.09901`, Baoquan Zhou, Hao Wang, Tianxu Wang, Daqing Jiang, *Stochastic generalized Kolmogorov systems with small diffusion: II. Explicit approximations for periodic solutions in distribution*, 2024).

All nine mathematical discrepancies below are local and repairable: each has a formally verified counterexample and sharp repair in `Papers/arxiv_2407_09901/Errata.lean` (under standard Lean axioms), and all downstream theorems in the formalization use the repaired statements.

---

### 1. Lemma 2.1 (`SPSD_approximation_II.tex:247-249`): Omitted symmetry hypothesis on $C$

- **Compiled statement**: For any $A \in \mathbb{R}^{l \times l}$ with $s_i s_j \neq 1$ for all eigenvalues $s_i, s_j$ of $A$, and *for any* $C \in \mathbb{R}^{l \times l}$, there exists a unique *symmetric* matrix $B$ solving $\Im_d(B, A, C) = A B A^\top - B + C = \mathbb{O}$.
- **Discrepancy**: Because $B - A B A^\top$ is symmetric whenever $B$ is symmetric, no symmetric solution $B$ can exist if $C$ is not symmetric.
- **Counterexample**: `Papers.arxiv_2407_09901.errata_lemma2_1_missing_symm_counterexample` ($l = 2$, $A = 0$, $C = E_{12}$).
- **Sharp repair**: Existence of a unique general solution holds for arbitrary $C$ (`Papers.arxiv_2407_09901.lemma2_1_barraud_general`), and a symmetric solution exists if and only if $C = C^\top$ (`Papers.arxiv_2407_09901.errata_lemma2_1_symm_iff`, `Papers.arxiv_2407_09901.lemma2_1_barraud_symm`).

### 2. Definition 2.4 (`SPSD_approximation_II.tex:236-243`): Illustrative matrix display entries for $\mathscr{G}_{c,A}$

- **Compiled statement**: The componentwise definition in Eq. `(2.1)` (`L228-232`) sets $\mathscr{G}_{c,A}(i, j) = a_{i-j} + a_{i+j-2}$ for $i, j \in \{2,\dots,l\}$, $i \neq j$, and $\mathscr{G}_{c,A}(i, i) = 1 + a_{2i-2}$. The illustrative matrix display immediately following (`L242`) prints the $(l, 2)$ entry as $a_{l-2}$ (omitting $+ a_l$) and, when read at $l = 2$, the $(2, 2)$ entry as $1$ instead of $1 + a_2$.
- **Discrepancy**: For $l = 3$, Eq. `(2.1)` gives $\mathscr{G}_{c,A}(3, 2) = a_1 + a_3 \neq a_1$ whenever $a_3 \neq 0$; for $l = 2$, Eq. `(2.1)` gives $\mathscr{G}_{c,A}(2, 2) = 1 + a_2 \neq 1$ whenever $a_2 \neq 0$.
- **Counterexample**: `Papers.arxiv_2407_09901.errata_def2_4_display_counterexample` (`standardCM ![0, 0, 1/4]` on `Fin 3` and `standardCM ![0, 1/4]` on `Fin 2`).
- **Sharp repair**: Follow Eq. `(2.1)` verbatim: $\mathscr{G}_{c,A}(l, 2) = a_{l-2} + a_l$ ($l \ge 3$) and $\mathscr{G}_{c,A}(2, 2) = 1 + a_2$ ($l \ge 2$) (`Papers.arxiv_2407_09901.errata_def2_4_sharp_entries`).

### 3. Eqs. `(3.14)` `(i-2)` (`L479`), Algorithm 2 `(2-ii)` (`L791`), and Algorithm 4 `(4-ii)` (`L1038`): Off-by-one stopping-index range

- **Compiled statement**: The stopping condition writes $\overline{a}_{j, \eta_k}^{\lfloor[1]\phi_k, \eta_k\rfloor} = 0$ for all $j \in \mathbb{S}_n^{\eta_k+1} = \{\eta_k + 2, \dots, n\}$ (and analogously for $\overline{\eta}_k$ in `(2-ii)` and $\overline{\delta}_k$ in `(4-ii)`), where $\mathbb{S}_n^k = \{k+1, \dots, n\}$ (Table 1, `L195`).
- **Discrepancy**: Excluding $j = \eta_k + 1$ allows the subdiagonal entry $(\eta_k + 1, \eta_k)$ to be nonzero, breaking the block-upper-triangular decoupling needed in Eq. `(3.23)` (`L542`).
- **Counterexample**: `Papers.arxiv_2407_09901.errata_eq3_14_stopping_index_counterexample` ($n = 2$, $A = \begin{pmatrix} 1/2 & 0 \\ 1/2 & 1/2 \end{pmatrix}$, $\eta = 1$).
- **Sharp repair**: Quantify over $j \in \mathbb{S}_n^{\eta_k} = \{\eta_k + 1, \dots, n\}$ (matching Algorithms 1 and 3 and `IsElimPivotChain.stop_col`); see `Papers.arxiv_2407_09901.errata_eq3_14_sharp_repair`.

### 4. Theorem 3.1 Proof, Case 2 after `(3.27)` (`SPSD_approximation_II.tex:605`): Eigenvalue sum instead of product in determinant

- **Compiled statement**: $|A_{[1]s,\phi_k}^{(\eta_k)} - \mathbf{I}_{\eta_k}| = (-1)^{\eta_k} \psi_{A_{[1]s,\phi_k}^{(\eta_k)}}(1) = (-1)^{\eta_k} \sum_{i=1}^{\eta_k} (1 - \lambda_i) \neq 0$.
- **Discrepancy**: Evaluating the characteristic polynomial at $1$ yields the product $\prod_{i=1}^{\eta_k} (1 - \lambda_i)$, not the sum $\sum_{i=1}^{\eta_k} (1 - \lambda_i)$.
- **Counterexample**: `Papers.arxiv_2407_09901.errata_case2_det_sum_counterexample` ($A = \text{standardCM} ![-1, 1/4]$ with repeated eigenvalue $1/2$: $\det(A - I_2) = 1/4 \neq 1$).
- **Sharp repair**: $\det(M - I_m) = (-1)^m \psi_M(1) = (-1)^m \prod_{i=1}^m (1 - \lambda_i)$, which is nonzero whenever $M$ is Schur stable (`Papers.arxiv_2407_09901.errata_case2_det_prod_repair`).

### 5. Remark 4 (`SPSD_approximation_II.tex:863`): $X_{\epsilon, i}(t) \neq 0$ vs. $X^\star_i(t) \neq 0$

- **Compiled statement**: For periodic linear diffusion $G_c(t, \mathbf{X}_\epsilon(t)) = \mathrm{diag}(\sigma_1(t) X_{\epsilon, 1}(t), \dots, \sigma_n(t) X_{\epsilon, n}(t))$, the remark states that if $\sigma_i(t) > 0$ and $X_{\epsilon, i}(t) \neq 0$ for all $i, t$, then $\Gamma^\star(t) (\Gamma^\star(t))^\top \succ \mathbb{O}$ and $\Sigma_\epsilon^c(t) \succ \mathbb{O}$.
- **Discrepancy**: Since $\Gamma^\star(t) = G_c(t, \mathbf{X}^\star(t))$ is evaluated on the deterministic periodic orbit $\mathbf{X}^\star(t)$ rather than on $\mathbf{X}_\epsilon(t)$, a system with $\mathbf{X}^\star \equiv 0$ can have $X_{\epsilon, i}(t) > 0$ everywhere while $\Gamma^\star \equiv 0$, $\xi = 0$, and $\Sigma_\epsilon^c \equiv 0$.
- **Counterexample**: `Papers.arxiv_2407_09901.errata_rem3_4_nonzero_Xeps_counterexample` (1D geometric Brownian motion $dX_\epsilon = -X_\epsilon\,dt + \sqrt{\epsilon} X_\epsilon\,dW$ on $\mathbb{R}$ with $X^\star \equiv 0$ and $X_\epsilon(0) = 1$).
- **Sharp repair**: Require $X^\star_i(t) \neq 0$ for all $i, t$ (`Papers.arxiv_2407_09901.rem3_4_periodic_linear_diffusion`).

### 6. Theorems 4.1 (`(4.7)`, `SPSD_approximation_II.tex:913`) and 4.2 (`SPSD_approximation_II.tex:1025`): History vector uses $\sum$ instead of $\prod$

- **Compiled statement**: $\mathbf{H}_{[3]\mu_k, j} = \big(\sum_{i=0}^{j-1} (Q_{[3]\mu_k, i}^{-1})^\top P_{[3]\mu_k, i}\big) J_{[3]\mu_k} \mathbf{Y}$ (and the analogous sum for $\mathbf{H}_{[4]\overline{\mu}_k, j}$ in Theorem 4.2).
- **Discrepancy**: Replacing the matrix product $\prod_{i=0}^{j-1}$ (as in Theorems 3.1 and 3.2) by a matrix sum $\sum_{i=0}^{j-1}$ breaks both coordinate telescoping and the quadratic lower bound.
- **Counterexample**: `Papers.arxiv_2407_09901.errata_thm4_1_4_2_history_sum_counterexample` ($n = 2$, $A = \text{standardCM} ![0, 1/4]$, where $Y_2 = (0, 1)^\top$ gives $Y_2^\top \Sigma Y_2 = 16/15 < 64/15$).
- **Sharp repair**: Use the cumulative matrix product $\prod_{i=0}^{j-1} (Q_i^{-1})^\top P_i$ (`elimHistoryVec`), restoring telescoping and the quadratic lower bound (`Papers.arxiv_2407_09901.errata_thm4_1_4_2_history_prod_repair`, `Papers.arxiv_2407_09901.thm4_1_quad_lower_bound`, `Papers.arxiv_2407_09901.thm4_2_quad_lower_bound`).

### 7. Section 5, after Eq. `(5.3)` (`SPSD_approximation_II.tex:1100`): Limit of $\mathbb{E}[r(t)]$ as $t \to 0$

- **Compiled statement**: With $\mathbb{E}[r(t)] = \overline{r} + (r(0) - \overline{r}) e^{-m_0 t}$, the paper writes $\lim_{t \to 0} \mathbb{E}[r(t)] = \overline{r}$.
- **Discrepancy**: As $t \to 0$, $\mathbb{E}[r(t)] \to r(0)$, which equals $\overline{r}$ if and only if $r(0) = \overline{r}$; the mean-reversion limit $\overline{r}$ holds as $t \to \infty$ (for $m_0 > 0$).
- **Counterexample**: `Papers.arxiv_2407_09901.errata_sec5_ou_mean_t0_counterexample` ($r_0 = 0, \overline{r} = 1, m_0 = 1$).
- **Sharp repair**: $\lim_{t \to 0} \mathbb{E}[r(t)] = r(0)$ (equaling $\overline{r}$ iff $r(0) = \overline{r}$), $\lim_{t \to \infty} \mathbb{E}[r(t)] = \overline{r}$ ($m_0 > 0$), and $\lim_{t \to 0} \mathrm{Var}(r(t)) = 0$ (`Papers.arxiv_2407_09901.errata_sec5_ou_mean_sharp_repair`).

### 8. Section 5, after Eq. `(5.5)` (`SPSD_approximation_II.tex:1165-1168`): Determinant formula for $|\nabla_0(\theta)|$

- **Compiled statement**:
  $$|\nabla_0(\theta)| = (\sigma_0 \pi)^2 \left[ \frac{e^{2m_0\theta} - 1}{m_0(m_0^2\theta^2 + 4\pi^2)} + \frac{e^{2\overline{r}\theta} - 1}{\overline{r}(\overline{r}^2\theta^2 + 4\pi^2)} - \left(\frac{e^{(\overline{r}+m_0)\theta} - 1}{(\overline{r}+m_0)((\overline{r}+m_0)^2\theta^2 + 16\pi^2)}\right)^2 \right] > 0,$$
  written as a sum of two integrals minus the square of the cross-integral (omitting the product structure and the prefactor $(\frac{\sigma_0^2 \overline{r}}{b(\overline{r}-m_0)})^2$).
- **Discrepancy**: The printed right-hand side is strictly negative for Example 5.1 Case (I) parameters ($\overline{r} = 0.5, m_0 = 0.3, b = 0.5, \sigma_0 = 0.1, \theta = 50$), whereas the true determinant $|\nabla_0(\theta)| = \hbar_{11}(\theta)\hbar_{22}(\theta) - \hbar_{12}(\theta)^2$ is strictly positive.
- **Counterexample**: `Papers.arxiv_2407_09901.errata_sec5_nabla0_det_counterexample`.
- **Sharp repair**: With $J(a) = \int_0^\theta e^{as} \sin^2(2\pi s/\theta)\,ds$, we have $|\nabla_0(\theta)| = \bigl(\frac{\sigma_0^2 \overline{r}}{b(\overline{r}-m_0)}\bigr)^2 \bigl(J(2m_0) J(2\overline{r}) - J(\overline{r}+m_0)^2\bigr) > 0$ by Cauchy--Schwarz and $\nabla_0(\theta) \succ \mathbb{O}$ (`Papers.arxiv_2407_09901.errata_sec5_nabla0_det_sharp_repair`, `Papers.arxiv_2407_09901.logisticOUNabla0_period_posDef`).

### 9. Corollary 4.1(2) (`SPSD_approximation_II.tex:1073`): $\overline{\delta}_{k_3} = n$ vs. $\delta_{k_3} = n$

- **Compiled statement**: Condition `(2)` writes $\overline{\delta}_{k_3} = n$, $\exists\, k_3 \in \mathbb{S}_\omega^0$ (mixing the Algorithm 4 stopping index $\overline{\delta}$ with the Algorithm 3 index set $\mathbb{S}_\omega^0$).
- **Discrepancy**: A pivot chain of length $n$ for $\overline{\mu}_1$ under the unrotated monodromy matrix need not imply $\Sigma_\epsilon^d(0) \succ \mathbb{O}$ when the Algorithm 3 rank $\omega < n$ and $\delta_{k_3} < n$.
- **Counterexample**: `Papers.arxiv_2407_09901.errata_cor4_1_cond2_counterexample` ($n = 2$, $A_3 = \begin{pmatrix} 1/2 & 1 \\ 0 & 1/2 \end{pmatrix}$: $\mu_1 = 0$ has $\delta_1 = 1$ and singular solution $(4/3) \amalg_{2,0}$, while $\overline{\mu}_1 = 1$ has $\overline{\delta}_1 = 2$).
- **Sharp repair**: Condition `(2)` requires $\delta_{k_3} = n$ for some $k_3 \in \mathbb{S}_\omega^0$ (`Papers.arxiv_2407_09901.cor4_1_of_thm4_1`, `Papers.arxiv_2407_09901.cor4_1`).

---

### Standing Regularity and Domain Clarifications

- **Assumption 2.1 (`PNOAAssumptionOn`, `Defs.lean`)**: Parametrizes the invariant state domain `U : Set (Fin n → ℝ)` (`Set.univ` for global PNOA `PNOAAssumption`, and `ℝ₊ × ℝ` in Section 5's Logistic--OU system) and explicitly records continuity of the linearized drift Jacobian `t ↦ C^\star(t)` (`continuous_jacobian`) and noise matrix `t ↦ \Gamma^\star(t)` (`continuous_noise`) along `X^\star`, as required for Dyson-series fundamental matrices and continuous Bochner integration in `diffusionGramian`.
- **Assumption 2.2 (`PLNAAssumption`, `Defs.lean`)**: Uses `ε₀ : ℝ≥0∞` (`0 < ε₀`, allowing `ε₀ = ∞`) with `ENNReal.ofReal ε < ε₀` alongside `0 < ε < ε₁`, and explicitly records continuity of `t ↦ D^\star(t)` (`continuous_logJacobian`) and `t ↦ \Lambda^\star(t)` (`continuous_logNoise`) in the active `ε` regime.
- **Proposition 2.1 (`prop2_1_standardL0`, `StandardEquations.lean`)**: Explicitly requires `0 < l`, which is implicit in the paper's `l × l` companion matrix notation `(2.1)` (`2 ≤ i, j ≤ l`) and `\amalg_{l, 1}`.
- **Theorems 3.1 and 4.1 (`PNOA.lean`, `PLNA.lean`)**: Formalize the exact deviation SDE (`(3.2)`) and log-Itô formula (`(4.1)`), the unique Lyapunov covariance characterizations and spectral quadratic lower bounds, and the linearized periodic Gaussian / log-normal approximate SPSDs (`thm3_1_linearized_sps`, `thm3_1_exists_linearized_sps`, `thm4_1_logNormal_sps`, `thm4_1_exists_logNormal_sps`), matching the analytical results proved in the paper (no quantitative $O(\epsilon)$ distance bound between the nonlinear and linearized invariant laws is proved in the source).

---

### Minor Cosmetic Typos Noted During Formalization

- **Eq. `(5.5)` (`SPSD_approximation_II.tex:1159`)**: A stray `$dt$` appears inside the third argument of $\Im_d(\Sigma_\epsilon^c(0), \boldsymbol{\Phi}_{C^\star}(\theta), \epsilon \boldsymbol{\Phi}_{C^\star}(\theta) \nabla_0(\theta) (\boldsymbol{\Phi}_{C^\star}(\theta))^\top)$.
- **Appendix A, Eq. `(a.7)` (`SPSD_approximation_II.tex:1417-1418, 1430`)**: The dimension index $l$ is momentarily printed as $n$ in $-\sum_{i=1}^n a_i \gamma_i$ and $q_{1,n-1}$, and the $(4, l)$ entry of the Toeplitz matrix at `L1430` prints $q_{1,l-2}$ instead of $q_{1,l-3}$.
