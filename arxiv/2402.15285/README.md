# Generative Modelling with Tensor Train Approximations of Hamilton–Jacobi–Bellman Equations (`arXiv:2402.15285v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, tensor-train discretizations, low-rank solver
algorithms, rank bounds, and spectral/perturbation analyses of `arXiv:2402.15285v1`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
*Generative Modelling with Tensor Train approximations of Hamilton--Jacobi--Bellman equations*
by David Sommer, Robert Gruhlke, Max Kirstein, Martin Eigel, and Claudia Schillings
(`arXiv:2402.15285v1`). Each item cites the exact compiled LaTeX location in
the source archive and pairs a compiling counterexample on canonical carriers with
the amended statement proved under standard Lean axioms.

---

### 1. Spatially Constant Trace Term in the Shifted HJB Equation for Gaussian Potentials

- **Source location**: `02_diffusion_processes.tex`, Section 2 (line 82), and `08_Appendix.tex`,
  Appendix B (lines 96 and 108) of `arXiv:2402.15285v1`.
- **Source statement**: For a zero-mean Gaussian target density with symmetric positive-definite
  covariance $\Sigma \in \mathbb{R}^{d \times d}$, the shifted HJB equation in Section 2,
  $\partial_t v_t = \Delta v_t + x \cdot \nabla v_t - \|\nabla v_t\|_2^2$,
  is stated to have the homogeneous quadratic solution $v_t(x) = x^\intercal P_t x$, where $P_t$
  solves a matrix Riccati differential equation, appealing to coincidence of the deterministic and
  stochastic linear-quadratic optimal-control value functions.
- **Note**: While the optimal feedback control $u(s) = -4 P_s x(s)$ and spatial score
  gradient $\nabla v_t(x) = 2 P_t x$ coincide between the deterministic and stochastic LQR
  formulations, the stochastic diffusion term contributes $\Delta(x^\intercal P_t x) =
  2\,\mathrm{tr}(P_t)$ to the PDE right-hand side. Evaluating $\partial_t(x^\intercal P_t x) =
  \Delta(x^\intercal P_t x) + x \cdot \nabla(x^\intercal P_t x) - \|\nabla(x^\intercal P_t x)\|_2^2$
  at $x = 0$ forces $0 = 2\,\mathrm{tr}(P_t)$, which fails at $t = 0$ for every $d \ge 1$ and
  symmetric positive-definite $\Sigma^{-1}$ since $\mathrm{tr}(P_0) > 0$.
- **Counterexample and repair in Lean (`Papers/arxiv_2402_15285/DiffusionHJB.lean`)**:
  - Counterexample: `Papers.arxiv_2402_15285.no_pure_quadratic_solvesShiftedHJB` proves that for
    any $d \ge 1$, $T > 0$, and positive-definite $\Sigma^{-1}$, no differentiable trajectory
    $P : \mathbb{R} \to \mathrm{Matrix}\,(\mathrm{Fin}\,d)\,(\mathrm{Fin}\,d)\,\mathbb{R}$ on
    $[0, T]$ with $P_0 = \frac{1}{2}\Sigma^{-1}$ (or $P_0 = \Sigma^{-1}$) solves
    `SolvesShiftedHJB T (fun t x ↦ x ⬝ᵥ (P t *ᵥ x))`.
  - Adjusted formulation: `Papers.arxiv_2402_15285.quadratic_add_scalar_solvesShiftedHJB_iff` proves that
    $v_t(x) = x^\intercal P_t x + c_t$ solves `SolvesShiftedHJB T v` if and only if
    $P'_t = 2 P_t - 4 P_t^2$ and $c'_t = 2\,\mathrm{tr}(P_t)$ on $[0, T]$, while leaving
    $\nabla v_t(x) = 2 P_t x$ (`gradVec_quadratic_add_scalar_ofLp`) and the linear reverse-SDE
    drift $(I_d - 4 P_s) y$ (`reverseDrift_gaussian_zero_eq`) unchanged.

---

### 2. Rank Equality Criterion Under Truncated Legendre Slice Integration

- **Source location**: `03_TTs.tex`, lines 83–86 of `arXiv:2402.15285v1`.
- **Source statement**: For a function $f : K \to \mathbb{R}$ of FTT rank $\overline{\bm{r}}$
  approximated by its degree-$\bm{n}$ orthonormal Legendre expansion $\bm{C} \in
  \mathbb{R}^{\bm{n}+1}$ of TT rank $\bm{r}$, lines 83–86 state that $\overline{\bm{r}} = \bm{r}$
  whenever $\int_{a_i}^{b_i} F_i(x_i) p_\alpha^i(x_i)\,\mathrm{d}x_i \ne \bm{0}$ for all
  $i = 1, \dots, d$ and $\alpha = 0, \dots, n_i$.
- **Note**: Nonvanishing of each integrated core matrix for $\alpha \le n_i$ does not prevent
  high-degree FTT channels ($\alpha > n_i$) from being projected out by degree truncation, nor does
  it prevent distinct columns/rows of the truncated core matrices from becoming linearly dependent.
  Consequently, a function outside $\mathrm{span}\,\Pi_{\bm{n}}$ can have minimal FTT rank
  $\overline{\bm{r}}$ and nonzero integrated core matrices at every $\alpha \le n_i$, while its
  truncated Legendre coefficient tensor $\bm{C}$ has strictly smaller TT rank
  $\bm{r} < \overline{\bm{r}}$.
- **Counterexample and repair in Lean (`Papers/arxiv_2402_15285/LinearOperators.lean`)**:
  - Counterexample: On $K = [-1, 1]^2$ with truncation degree $\bm{n} = (1, 1)$,
    `Papers.arxiv_2402_15285.fttRankGapFunc`
    ($f(x_1, x_2) = (p_0(x_1) + p_1(x_1))(p_0(x_2) + p_1(x_2)) + p_2(x_1) p_2(x_2)$) has minimal
    FTT bond rank $\overline{\bm{r}} = (1, 2, 1)$ (`admitsFTTRep_fttRankGapFunc`), every integrated
    core matrix of `fttRankGapRep` for $\alpha \in \{0, 1\}$ is nonzero
    (`fttRankGapRep_integrated_core_ne_zero`), yet the truncated $L^2(K)$ Legendre coefficient
    tensor `l2LegendreCoeff (fun _ ↦ -1) (fun _ ↦ 1) (fun _ ↦ 1) fttRankGapFunc` is the all-ones
    $2 \times 2$ matrix of exact TT rank $(1, 1, 1)$ (`l2LegendreCoeff_fttRankGapFunc`).
  - Adjusted formulation: `Papers.arxiv_2402_15285.admitsTTWithRanks_l2LegendreCoeff_of_admitsFTTRep` and
    `le_of_hasTTRank_l2LegendreCoeff_of_admitsFTTRep` prove the general upper bound
    $\bm{r} \le \overline{\bm{r}}$ for continuous functions on $K$, and
    `admitsFTTRep_hypercube_polyEval_iff_admitsTTWithRanks` proves exact FTT/TT rank coincidence on
    $\mathrm{span}\,\Pi_{\bm{n}}$.

---

### 3. Multivariate Index Set in the Parseval Projection Error Formula

- **Source location**: `03_TTs.tex`, Section 3.3, lines 515–518 of `arXiv:2402.15285v1`.
- **Source statement**: Following Lemma 3.6, the squared $L^2(K)$
  truncation error for $\bm{n} \le \bm{m}$ and $\bm{A} \in \mathbb{R}^{\bm{m}+1}$ is written as
  $\|\mathcal{P}_{\bm{m},\bm{n}} v_{\bm{A}} - v_{\bm{A}}\|_{L^2(K)}^2 =
  \sum_{\alpha_1 = n_1 + 1, \dots, \alpha_d = n_d + 1}^{m_1, \dots, m_d}
  \bm{A}[\alpha_1, \dots, \alpha_d]^2$.
- **Note**: As stated in the surrounding prose ("adding the squares of the elements that are
  eliminated by the projection"), the eliminated multi-indices form the complement
  $\{\bm{\alpha} \in [\bm{m}] : \neg(\forall i,\, \alpha_i \le n_i)\}$. For $d = 1$ this coincides
  with $\alpha_1 \ge n_1 + 1$, whereas for $d \ge 2$ the simultaneous lower bound
  $\forall i,\, \alpha_i \ge n_i + 1$ sums only over the strict upper corner and omits mixed-degree
  modes where $\alpha_i > n_i$ in one coordinate and $\alpha_j \le n_j$ in another.
- **Counterexample and repair in Lean (`Papers/arxiv_2402_15285/ProjectionRetraction.lean`)**:
  - Counterexample: On $K = [-1, 1]^2$ with $\bm{n} = (0, 0)$, $\bm{m} = (1, 1)$, and
    $\bm{A} = e_{(1, 0)}$, `Papers.arxiv_2402_15285.not_parseval_strict_corner_sum_two` proves
    that $\|\mathcal{P}_{\bm{m},\bm{n}} v_{\bm{A}} - v_{\bm{A}}\|_{L^2(K)}^2 = 1$ while the
    strict-corner sum over $\{\bm{\alpha} : \forall i,\, \alpha_i \ge n_i + 1\}$ equals $0$.
  - Adjusted formulation: `Papers.arxiv_2402_15285.integral_polyProjOp_sub_sq_eq` proves the exact
    Parseval identity over $\{\bm{\alpha} \in [\bm{m}] : \neg(\forall i,\, \alpha_i \le n_i)\}$ for
    all $d$, and `integral_polyProjOp_sub_sq_eq_fin_one` recovers the lower-bounded sum for $d = 1$.

---

### 4. Surrogate Score Sign in the Discrete Reverse-Time Sampling Update

- **Source location**: `05_Numerics.tex`, Algorithm 3, line 56 of
  `arXiv:2402.15285v1`.
- **Source statement**: With $v_{t_n} \approx -\log \pi_{t_n}$ (`05_Numerics.tex`, line 5), line 56
  of Algorithm 3 writes the Euler–Maruyama reverse-time update as
  $z_{n+1}^i = z_n^i + [z_n^i + (2 - \lambda)\nabla v_{\bm{Y}_{T-t_n}}(z_n^i)]\tau_n^i +
  \sqrt{2(1 - \lambda)\tau_n}\,\xi_n$.
- **Note**: In Remark 2.1 (`02_diffusion_processes.tex`, Section 2), the reverse-time drift is
  $Y_t + (2 - \lambda)\nabla \log \pi_{T-t}(Y_t)$. Substituting
  $\log \pi_{T-t_n} \approx -v_{\bm{Y}_{T-t_n}}$ flips the sign of
  the gradient term to $-(2 - \lambda)\nabla v_{\bm{Y}_{T-t_n}}(z_n^i)$ (matching line 60 of the
  same algorithm, which uses $-\tau \nabla v_{\bm{Y}_{T-t_n}}$ for Langevin postprocessing). With a
  `+` sign, the deterministic flow step ($\lambda = 1$) on the stationary standard normal potential
  $v_\infty(z) = \frac{1}{2}\|z\|_2^2$ maps $z \mapsto (1 + 2\tau) z$, driving nonzero states away
  from the invariant distribution.
- **Counterexample and repair in Lean (`Papers/arxiv_2402_15285/LowRankSolver.lean`)**:
  - Counterexample: `Papers.arxiv_2402_15285.norm_lt_reverseSamplingPlus_stdNormal` proves that
    for any $\tau > 0$ and $z \ne 0$, $z + \tau(z + (2 - 1)\nabla v_\infty(z)) = (1 + 2\tau) z$ has
    Euclidean norm strictly larger than $\|z\|_2$.
  - Adjusted formulation: `Papers.arxiv_2402_15285.reverseSamplingStep` uses
    $z + \tau(z - (2 - \lambda)\nabla v_{\mathrm{surr}}(z)) + \sqrt{2(1 - \lambda)\tau}\,\xi$, and
    `reverseSamplingStep_drift_and_stationary` proves exact agreement with `reverseDrift` whenever
    $v_{\mathrm{surr}} = -\log \pi_{T-t}$ as well as exact stationarity at $v_\infty$, $\lambda = 1$.

---

### 5. Bivariate ($d = 2$) FTT Bond Rank of Coupled Positive-Definite Quadratics

- **Source location**: `08_Appendix.tex`, Section D, Lemma D.1, lines
  218–221 of `arXiv:2402.15285v1`.
- **Source statement**: For a symmetric positive-definite matrix $M \in \mathbb{R}^{d \times d}$
  and $f(x) = x^\intercal M x$, Lemma D.1 states that $f$ has FTT rank
  $\bm{r} = 2 \in \mathbb{N}$ when $d = 2$, arguing in line 221 that the FTT rank coincides with
  the $2 \times 2$ matrix rank of $M$.
- **Note**: While the bilinear form $(x_1, x_2) \mapsto x_1 M x_2$ is represented in the
  1-dimensional basis $\{x\}$ of rank $\le 1$, the quadratic form
  $f(x_1, x_2) = m_{11} x_1^2 + 2 m_{12} x_1 x_2 + m_{22} x_2^2$ spans $\{1, x_1, x_1^2\} \otimes
  \{1, x_2, x_2^2\}$ with $3 \times 3$ anti-diagonal coefficient matrix $\mathrm{diag}(m_{22},
  2 m_{12}, m_{11})$. Because $m_{11} > 0$ and $m_{22} > 0$ for positive-definite $M$, this
  separation rank equals $3$ whenever $m_{12} \ne 0$ and equals $2$ if and only if $m_{12} = 0$
  (matching the general formula $2 + \min(1, d - 1) = 3$ at $d = 2$).
- **Counterexample and repair in Lean (`Papers/arxiv_2402_15285/FTTRankBounds.lean`)**:
  - Counterexample: For the symmetric positive-definite matrix
    $M = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ (`errataQuadMat2D`,
    `posDef_errataQuadMat2D`), `Papers.arxiv_2402_15285.not_admitsFTTRep_rank_two_errataQuadMat2D`
    proves that $x \mapsto x^\intercal M x$ does not admit FTT bond rank `![1, 2, 1]` on
    $[-5, 5]^2$, while `admitsFTTRep_rank_three_errataQuadMat2D` proves it admits FTT bond rank
    `![1, 3, 1]` on $\mathbb{R}^2$.
  - Adjusted formulation: `Papers.arxiv_2402_15285.admitsFTTRep_bivariate_quadratic_rank_two_iff` proves
    that for any positive-definite $M \in \mathbb{R}^{2 \times 2}$ and nondegenerate rectangle
    $K = [a_1, b_1] \times [a_2, b_2]$, $x^\intercal M x$ admits FTT bond rank `![1, 2, 1]` on $K$
    if and only if $M_{0,1} = 0$, and `admitsFTTRep_quadraticForm` proves the unified FTT rank bound
    $\overline{r}_k = 2 + \min(k, d - k)$ across all $d \ge 1$.

---

### 6. Diagonal Gaussian Stiffness Eigenvectors at $a_{ii} = 1/2$ and Mixed-Sign Spectral Radius

- **Source location**: `08_Appendix.tex`, Appendix E.3 (lines 425 and 455–460), and
  `04_Solver.tex`, lines 144–148 of `arXiv:2402.15285v1`.
- **Source statement**: For a diagonal Gaussian potential $g(x) = \frac{1}{2}x^\intercal
  \mathrm{diag}(a_{ii}) x$ on $\Pi_{(2, \dots, 2)}$, Appendix E.3 writes:
  1. $x_i \partial_i v_{\bm{C}}$ via $T_{i,2}^{-1} M_{xd}^i T_{i,2}^{-1}$ (line 425) and the
     principal eigenvector of $H_i = T_{i,2}^{-1}(M_{dd}^i + (1 - 2a_{ii})M_{xd}^i)T_{i,2}$ as
     $\hat{v}_i = T_{i,2}^{-1}(\frac{1}{1 - 2a_{ii}}, 0, 1)^\intercal T_{i,2}$ (line 457);
  2. $3^d$ tensor-product eigenvectors $v_1 \otimes \dots \otimes v_d$ spanning $\mathbb{R}^{3^d}$
     (lines 459–460); and
  3. "the largest absolute eigenvalue of $\bm{L} - 2\bm{M}$ is given by
     $2\sum_{i=1}^d |1 - 2a_{ii}|$" (line 460; compare `04_Solver.tex` line 144, which states that
     the eigenvalues "can be bounded by $2\sum_{i=1}^d |1 - 2a_{ii}|$").
- **Note**:
  1. Line 425 has an inverted right factor $T_{i,2}^{-1}$ in place of $T_{i,2}$ (already written as
     $T_{i,2}^{-1} M_{xd}^i T_{i,2}$ on line 441), and line 457 appends an extraneous right matrix
     factor $T_{i,2}$ to the column vector $T_{i,2}^{-1}(\frac{1}{1 - 2a_{ii}}, 0, 1)^\intercal$.
  2. At the positive-definite stationary parameter $a_{ii} = 1/2$, $1 - 2a_{ii} = 0$, so
     $(1 - 2a_{ii})^{-1}$ is undefined and $H_i = T_{i,2}^{-1} M_{dd}^i T_{i,2}$ is a nonzero
     nilpotent matrix ($H_i \ne 0$, $H_i^2 = 0$) with $\dim \ker H_i = 2 < 3$, which is not
     diagonalizable.
  3. Each mode eigenvalue $\lambda_i \in \{0, 1 - 2a_{ii}, 2(1 - 2a_{ii})\}$ has the same sign as
     $1 - 2a_{ii}$ (or vanishes). When $1 - 2a_{ii}$ takes both positive and negative values across
     modes $i \in \{1, \dots, d\}$, positive and negative mode contributions cannot reinforce in
     $\sum_{i=1}^d \lambda_i$, so $2\sum_{i=1}^d |1 - 2a_{ii}|$ is a strict upper bound rather than
     an attained eigenvalue.
- **Counterexample and repair in Lean (`Papers/arxiv_2402_15285/GaussianSpectrum.lean`)**:
  - Counterexamples:
    - Nilpotent Jordan block at $a_{ii} = 1/2$: `legendreDiagStiffMat_half_ne_zero`,
      `legendreDiagStiffMat_half_mul_self`, and `finrank_ker_legendreDiagStiffMat_half` prove that
      for any $a_0 < b_0$, $H_i \ne 0$, $H_i^2 = 0$, and $\dim \ker H_i = 2 < 3$.
    - Mixed-sign spectral radius: for the positive-definite diagonal matrix
      $A = \mathrm{diag}(1/4, 3/4)$ on $[-5, 5]^2$,
      `Papers.arxiv_2402_15285.errata_diagGaussian_mixed_sign_two` proves that $A \succ 0$, the
      exact largest absolute eigenvalue of $\bm{L} - 2\bm{M}$ is $1$ (attained at $\pm 1$), whereas
      $2\sum_{i=1}^2 |1 - 2a_{ii}| = 2$ and neither $2$ nor $-2$ is an eigenvalue.
  - Adjusted formulations: `legendreCoordMulMat_mul_gaussFirstDerivMat` and `principalModeEigenvector_spec`
    ($a_{ii} \ne 1/2$) establish the repaired similarity and eigenvector identities;
    `hasEigenvalue_legendreDiagStiffMat_iff` and `hasEigenvalue_diagGaussianStiffnessOp_iff` prove
    the exact univariate and multivariate point spectra unconditionally for **all**
    $a_{ii} \in \mathbb{R}$ (including $a_{ii} = 1/2$ via upper-triangular monomial intertwining);
    `abs_eigenvalue_diagGaussianStiffnessOp_le` proves the upper bound
    $|\mu| \le 2\sum_{i=1}^d |1 - 2a_{ii}|$ of Section 4.1; and
    `maxAbsDiagGaussianEigenvalue_eq_two_sum_abs_iff` proves that the exact spectral radius
    $\max(2\sum_i \max(1 - 2a_{ii}, 0),\, 2\sum_i \max(2a_{ii} - 1, 0))$ equals
    $2\sum_{i=1}^d |1 - 2a_{ii}|$ if and only if all $1 - 2a_{ii}$ are $\ge 0$ or all are $\le 0$.

---

### 7. Sign and Precision-Matrix Exponent in the Homotopy Langevin Drift

- **Source location**: `05_Numerics.tex`, Section 5.3 (lines 309 and 316) of `arXiv:2402.15285v1`.
- **Source statement**: Motivating the Langevin postprocessing step of Algorithm 3, line 309 writes the homotopy Langevin SDE as
  $\mathrm{d}X_t = -\nabla \log \pi_{\max\{T-\alpha(t),0\}}(X_t)\,\mathrm{d}t + \sqrt{2}\,\mathrm{d}W_t$
  (Section 5.3, line 309), and for the isotropic Gaussian Ornstein–Uhlenbeck marginal
  $\mu_{X_s} = \mathcal{N}(0, \Sigma_s)$ with $\Sigma_s = (1 + (c - 1)e^{-2s}) I_d$ ($c > 1$), line
  316 writes $-\nabla \log \pi_{\max\{T-\alpha(t),0\}} = -\Sigma_{\max\{T-\alpha(t),0\}}$ and states
  that this drift uniformly provides negative eigenvalues.
- **Note**: For $\pi_s(x) = (2\pi \sigma_s^2)^{-d/2}\exp(-\frac{1}{2}\sigma_s^{-2}\|x\|_2^2)$
  ($\Sigma_s = \sigma_s^2 I_d$), the score is $\nabla \log \pi_s(x) = -\Sigma_s^{-1} x$ (as used on
  line 241 of the same section). Consequently, the negated score $-\nabla \log \pi_s(x)$ printed in
  lines 309 and 316 equals $+\Sigma_s^{-1} x = +\sigma_s^{-2} x$, which has strictly **positive**
  eigenvalues $+\sigma_s^{-2} > 0$, while line 316 also omits the inverse exponent `${}^{-1}$` on
  $\Sigma_{\max\{T-\alpha(t),0\}}$. Matching Algorithm 3 line 60 ($z - \tau \nabla v_s(z) +
  \sqrt{2\tau}\,\xi$ with $v_s = -\log \pi_s$), the intended overdamped Langevin drift is
  $+\nabla \log \pi_{\max\{T-\alpha(t),0\}}(x) = -\nabla v_{\max\{T-\alpha(t),0\}}(x) =
  -\Sigma_{\max\{T-\alpha(t),0\}}^{-1} x$.
- **Counterexample and repair in Lean (`Papers/arxiv_2402_15285/DiffusionHJB.lean`)**:
  - Counterexample: `Papers.arxiv_2402_15285.neg_gradVec_log_ouIsoDensity_pos_eigenvalue` proves
    that for $c > 1$, $-\nabla \log \pi_{\max(T-\alpha(t),0)}(x) =
    (\mathrm{ouIsoVar}\,c\,(\max(T-\alpha(t),0)))^{-1} x$ has strictly positive eigenvalue
    $(\mathrm{ouIsoVar}\,c\,(\max(T-\alpha(t),0)))^{-1} > 0$, with $s = 0$ scalar factor
    $c^{-1} \ne -c$ and $c^{-1} \ne c$.
  - Adjusted formulation: `Papers.arxiv_2402_15285.homotopyLangevin_drift_ouIsoDensity` proves that
    $+\nabla \log \pi_{\max(T-\alpha(t),0)}(x) = -\nabla(-\log \pi_{\max(T-\alpha(t),0)})(x) =
    -(\mathrm{ouIsoVar}\,c\,(\max(T-\alpha(t),0)))^{-1} x$ has eigenvalue uniformly bounded above by
    $-c^{-1} < 0$ for all $t \in \mathbb{R}$, and `homotopyLangevin_perturbation_exp_decay` proves
    exponential contraction $\|y_1(t) - y_2(t)\|_2 \le e^{-c^{-1} t}\|y_1(0) - y_2(0)\|_2 \le
    \|y_1(0) - y_2(0)\|_2$ along trajectories of $\dot{y}_s = \nabla \log \pi_{\max(T-\alpha(s),0)}(y_s)$
    on $[0, T]$.

## Source & Attribution

- **Title**: *Generative Modelling with Tensor Train approximations of Hamilton--Jacobi--Bellman equations*
- **Author(s)**: David Sommer, Robert Gruhlke, Max Kirstein, Martin Eigel, Claudia Schillings
- **Copyright**: Copyright © 2024 David Sommer, Robert Gruhlke, Max Kirstein, Martin Eigel, Claudia Schillings (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15285 (`arXiv:2402.15285v1`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

All Lean declarations live in `namespace Papers.arxiv_2402_15285` and are verified under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems and zero unproved conjecture assumptions:

- **Formalized mathematical content**: Every mathematical definition, PDE/ODE equivalence, FTT and
  TT operator construction, bond-rank bound, orthogonal Legendre projection, constructive TT-HOSVD
  rounding retraction, adaptive explicit Euler step-size and compression rule, dynamical low-rank
  tangent-space projection and rank-monotonicity barrier, benchmark potential, reverse-sampling /
  Langevin update, perturbation-growth bound, Bayesian PCE decomposition, and Gaussian stiffness
  spectrum across Sections 1–6 and Appendices A–E of `arXiv:2402.15285v1`.
- **Empirical / open-problem boundary**: Numerical simulation plots and empirical error curves in
  Section 5 (Figures 1–7) are computational experiments rather than mathematical theorems; the
  authors' open conjecture in Section 6 on general HJB flow rank preservation is discussed in the
  paper as a topic for future investigation rather than assumed or claimed as a theorem.
- **Global regularity convention**: `admitsFTTRep_hjbLin_hypercube` (Lemma 3.1) and
  `admitsFTTRep_hjbNonLin_hypercube` (Lemma 3.4) assume global `ContDiff ℝ 2 f` and
  `ContDiff ℝ 1 f`, respectively (together with `0 < d`), matching the globally defined
  `partialDeriv` and `secondPartialDeriv` operators on closed hypercubes `hypercube a b`.
- **Notation note on `NonLin`**: Equations `(2.7)` and `(3.16)` define
  $\mathrm{NonLin}(v) = -\|\nabla v\|_2^2$, whereas the prose and Lemma 3.4 in Section 3.2 omit the
  leading minus sign; both `fun x ↦ ‖gradVec f x‖ ^ 2` and `hjbNonLin f` satisfy the identical FTT
  bond-rank bound $2\bm{r}^2$ and are proved side by side in `NonlinearOperators.lean`.
- **Statement discrepancies**: Seven statement discrepancies in `arXiv:2402.15285v1` — together with
  compiling counterexamples and sharp amended theorems — are documented in
  `## Formalization Notes`.

---

## Module Map

| Module | Paper Sections | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2402_15285.lean` | Umbrella | Re-exports all eight modules of `Papers.arxiv_2402_15285`. |
| `Papers/arxiv_2402_15285/Defs.lean` | Sec. 2, Sec. 3.0, App. E | Coordinate calculus (`partialDeriv`, `secondPartialDeriv`, `gradVec`, `laplacian`, `divergence`), HJB operators (`hjbConst`, `hjbLin`, `hjbNonLin`, `hjbRhs`), compact hypercubes (`hypercube`), FTT representations (`FTTRep`, `AdmitsFTTRep`, `scaleBondRank`, `mulBondRank`, `sqBondRank`), $L^2([a_i, b_i])$-orthonormal Legendre tensor basis (`orthonormalLegendre`, `tensorLegendre`, `polySpace`, `polyEval`), and invertible basis change `legendreToMonomialMat` ($T_{i,n}$). |
| `Papers/arxiv_2402_15285/DiffusionHJB.lean` | Sec. 1–2, Sec. 5.3, App. A–B | Gibbs posterior density `gibbsDensity`, Ornstein–Uhlenbeck Fokker–Planck PDE `SolvesOUFokkerPlanck`, reverse-time drift `reverseDrift` and continuity PDE `solvesReverseContinuity_of_solvesOUFokkerPlanck` (Remark 2.1), Hopf–Cole equivalence `solvesOUFokkerPlanck_iff_solvesReverseHJB` and shift invariances, deterministic LQR completion of squares `detLQRCost_eq_quad_iff_feedback`, Gaussian HJB Riccati characterization `quadratic_add_scalar_solvesShiftedHJB_iff` (and pure-quadratic counterexample `no_pure_quadratic_solvesShiftedHJB`), and isotropic probability-flow instability vs. homotopy Langevin contraction (`probFlow_perturbation_exp_growth`, `ouIsoDensity`, `homotopyLangevin_drift_ouIsoDensity`, `homotopyLangevin_perturbation_exp_decay`, `neg_gradVec_log_ouIsoDensity_pos_eigenvalue`). |
| `Papers/arxiv_2402_15285/FTTRankBounds.lean` | Sec. 5.2, Sec. 6, App. C–D | Quadratic Gaussian FTT bond-rank bounds `admitsFTTRep_quadraticForm` and `admitsFTTRep_quadraticForm_hypercube` (`gaussianRankBound`, Lemma D.1) and $d = 2$ positive-definite rank-2 dichotomy `admitsFTTRep_bivariate_quadratic_rank_two_iff`, coordinate-additive and group-separable FTT HJB rank bounds (`admitsFTTRep_sum_coord`, `admitsFTTRep_hjbShifted_sum_coord`, `admitsFTTRep_add`, `admitsFTTRep_groupSeparable_univ`, `admitsFTTRep_groupSeparable_hypercube`, Lemma D.2 & Sec. 6), sharp rank-2 lower bound on `stdNormalPotential` (`two_le_bondRank_stdNormalPotential`), `covarianceError`, 20D mixed nonlinear potential (`mixedNonlinearPotential20D_mem_polySpace`, `admitsFTTRep_mixedNonlinearPotential20D`), and Bayesian PCE posterior decomposition (`bayesianPCEPotential_eq_add_parts`, `nonGaussianPart_mem_polySpace`, `gaussianUninformedPart_mem_polySpace`, `admitsFTTRep_cut_bayesianPCEPotential`). |
| `Papers/arxiv_2402_15285/LinearOperators.lean` | Sec. 3.0–3.1, App. E.1 | Smooth/continuous FTT core extraction on `hypercube a b`, $L^2(K)$ Legendre projection FTT-to-TT rank bound `admitsTTWithRanks_l2LegendreCoeff_of_admitsFTTRep`, polynomial FTT/TT rank equivalence `admitsFTTRep_hypercube_polyEval_iff_admitsTTWithRanks` and rank-gap counterexample `fttRankGapFunc`, continuous Laplace-like FTT linear rank bound `admitsFTTRep_hjbLin_hypercube` (Lemma 3.1), and discrete linear HJB operator `discreteLinOp` with polynomial intertwining `hjbLin_polyEval_eq` (Lemma 3.2) and TT rank bound `admitsTTWithRanks_discreteLinOp`. |
| `Papers/arxiv_2402_15285/NonlinearOperators.lean` | Sec. 3.2, App. E.2 | Corewise Kronecker FTT product `FTTRep.mul` and rank bounds `admitsFTTRep_mul` (Lemma 3.3), `admitsFTTRep_norm_gradVec_sq_hypercube`, and `admitsFTTRep_hjbNonLin_hypercube` (Lemma 3.4), discrete Legendre multiplication `discreteMulOp` and TT construction `ttLegendreMulDecomp` (Lemma 3.5), first-derivative matrices `legendreFirstDerivMat`, and discrete nonlinear / linearized HJB operators `discreteNonLinOp`, `discreteLinNonLinOp` with evaluation identities and $2\bm{r}^2$ TT rank bounds. |
| `Papers/arxiv_2402_15285/ProjectionRetraction.lean` | Sec. 3.3 | Continuous and discrete polynomial projections `polyProjOp` and `discreteProjOp` with intertwining `polyProjOp_polyEval_eq` (Lemma 3.6) and TT rank preservation `admitsTTWithRanks_discreteProjOp`, exact Parseval $L^2(K)$ error `integral_polyProjOp_sub_sq_eq` (and bivariate strict-corner counterexample `not_parseval_strict_corner_sum_two`), and constructive sequential-SVD TT rounding `ttHosvdDecomp` / `ttHosvdRound` onto `TensorTrain.lowRankTTManifold`. |
| `Papers/arxiv_2402_15285/LowRankSolver.lean` | Sec. 4.0–4.3, Sec. 5.0–5.3 | Equivalence of `SolvesProjectedHJB` and `SolvesTensorHJB` (Theorem 4.1), local linearization `linearizedTensorHJBRhs` and Fréchet derivative `hasFDerivAt_tensorHJBRhs` (Lemma 4.1), adaptive explicit Euler steps `eulerProjectStep` ($3\bm{r} + 2\bm{r}^2$ rank bound) and `eulerRetractStep`, retracted power iteration `powerIter_exact_of_eigentensor` (Algorithm 1), step-size criteria (`stiffnessStepSize`, `projStepSize`, `retractRelErrorLe`, `adaptiveEulerStepSize`, Algorithm 2), top-degree slice truncation `truncateModeDegree` and `adaptiveRankCap`, Frobenius orthogonal projection `frobeniusOrthProj` and DLRA rank barrier `dlra_underparametrized_ne_stdNormalPotential`, fast TT evaluation `polyEval_eq_fttPrefixMat` and storage bound `storageCount_polyTT_le`, and reverse-time / Langevin sampling (`reverseSamplingStep`, `langevinPostStep`, Algorithm 3). |
| `Papers/arxiv_2402_15285/GaussianSpectrum.lean` | Sec. 4.1, App. E.3 | Quadratic linearized HJB operator `gaussianGradBilinOp` and diagonal stiffness operator `diagGaussianStiffnessOp` (`discreteLinOp_add_two_proj_linNonLin_eq_diagGaussianStiffnessOp`), complete univariate and multivariate point spectra (`hasEigenvalue_legendreDiagStiffMat_iff`, `hasEigenvalue_diagGaussianStiffnessOp_iff`), nilpotent Jordan degeneracy at $a_{ii} = 1/2$ (`finrank_ker_legendreDiagStiffMat_half`), spectral upper bound `abs_eigenvalue_diagGaussianStiffnessOp_le`, sign-coherence equality criterion `maxAbsDiagGaussianEigenvalue_eq_two_sum_abs_iff`, and mixed-sign positive-definite counterexample `errata_diagGaussian_mixed_sign_two`. |

---

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2402_15285'
lake exe axioms --module 'Papers.arxiv_2402_15285'
```
