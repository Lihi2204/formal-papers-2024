# An L-BFGS-B Approach for Linear and Nonlinear System Identification Under $\ell_1$ and Group-Lasso Regularization (`arXiv:2403.03827v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, contractive stability similarity, DC-gain
regularization, bound-constrained nonsmooth optimization reformulations, state-saturation
operators, Extended Kalman Filter and Rauch–Tung–Striebel smoother recursions, and $R^2$
quality-of-fit metrics from Alberto Bemporad, *"An L-BFGS-B approach for linear and nonlinear
system identification under $\ell_1$ and group-Lasso regularization"* (`arXiv:2403.03827v3`).

## Formalization Notes

1. **Lower-bound sign in positive-box split constraint (Section 3.1, `main.tex:448`, `arXiv:2403.03827v3`)**:
   - **Compiled statement**: For a split variable $x_i = y_i - z_i$ with $y_i, z_i \ge 0$ and complementarity $y_i z_i = 0$, the text writes: *"if $x_{\min,i} > 0$, constrain $y_i \ge -x_{\min,i}$ and remove $z_i$."*
   - **Issue & formal counterexample**: Because $y_i \ge 0$ and $-x_{\min,i} < 0$, the inequality $y_i \ge -x_{\min,i}$ is automatically satisfied by $y_i = 0$ and does not enforce $y_i - z_i \ge x_{\min,i}$. A concrete counterexample ($x_{\min} = 1$, $y = 0$, $z = 0$) is proved in `Papers.arxiv_2403_03827.split_lowerBound_neg_sign_counterexample` (`Papers/arxiv_2403_03827/BoxAndSaturation.lean`).
   - **Formalization**: Under $0 \le y$, $0 \le z$, $y z = 0$, and $0 < x_{\min}$, the exact equivalence is $x_{\min} \le y - z \iff (z = 0 \land x_{\min} \le y)$, proved in `Papers.arxiv_2403_03827.le_split_iff_of_pos` (and extended to full positive boxes in `Papers.arxiv_2403_03827.split_mem_Icc_iff_of_pos`).

2. **Unsplit optimization variable count for the KUKA industrial robot benchmark (Section 4.3.1, `main.tex:657-658`, `arXiv:2403.03827v3`)**:
   - **Compiled statement**: *"As a result, the total number of variables to optimize is 1650, i.e., $\dim(\theta_x) + \dim(\theta_y) = 1590$ plus 12 components of the initial state $x_0$."*
   - **Issue & formal refutation**: The sum of $1590$ neural-network parameters ($1128$ for $f_x$ with layer dimensions $18 \to 36 \to 12$ plus $462$ for $f_y$ with layer dimensions $12 \to 24 \to 6$) and $12$ initial-state components is $1590 + 12 = 1602 \ne 1650$ (whereas the paper's immediately following line correctly states $2 \cdot 1590 + 12 = 3192$ split variables). The refutation is proved in `Papers.arxiv_2403_03827.robotBenchmarkParamCount_ne_1650` and the exact counts (`1128`, `462`, `1590`, `1602`, `3192`) via `NeuralNetwork.ANN.paramCount` are proved in `Papers.arxiv_2403_03827.robotBenchmarkParamCount_eq` (`Papers/arxiv_2403_03827/KalmanAndMetrics.lean`).

## Source & Attribution

- **Title**: *An L-BFGS-B approach for linear and nonlinear system identification under $\ell_1$ and group-Lasso regularization*
- **Author(s)**: Alberto Bemporad (IMT School for Advanced Studies Lucca, Italy)
- **Copyright**: Copyright © 2024 Alberto Bemporad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.03827 (`arXiv:2403.03827v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, optimization lemmas, corollaries, and algorithmic recursions in
Sections 2–4 and Appendix A (A.1–A.5) of `arXiv:2403.03827v3` are formalized inside
`namespace Papers.arxiv_2403_03827` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero additional axioms or conditional hypotheses:

- **Section 2 (`StateSpace.lean`)**: Parametric discrete-time state-space models in residual
  form (Eq. (1)) built on `Dynamics.stateRollout` and `Dynamics.rolledOutOutput`, total
  parameter dimension count, equivalence between the state-trajectory-constrained training problem
  (Eq. (2)) and the condensed unconstrained simulation-error problem
  (Eq. (3)), linear state-space identification (Eq. (4))
  using `Matrix.controlTrajectory` and `Matrix.vecL2NormSq` together with nonnegativity
  preservation for positive linear systems, and multi-experiment training with an initial-state
  encoder (Eq. (7)).
- **Sections 2.3–2.4, 3.1 Eq. (20) & Appendix A.1 (`MatrixContraction.lean`,
  `MatrixSteinBridge.lean`, `StabilityLyapunov.lean`, `StabilityConstraints.lean`,
  `StabilityAndDCGain.lean`)**: Asymptotic
  stability (`Matrix.IsSchurStable`, zero-input trajectory convergence, unit-disk spectrum, and
  Lyapunov/Stein characterization), invertible state-space similarity transformations preserving
  output trajectories, spectral-norm contraction sufficiency ($\|A\|_2 < 1$ and the spectral-norm
  contraction constraint $\|A\|_2^2 < 1$ of Eq. (8)), **Lemma 1** (Section 2.3 and Appendix A.1)
  proving existence of a contractive similarity transformation via Lyapunov and Cholesky
  decomposition $T^T T = P$ (which shows Eq. (8) is without loss of generality) with
  non-degenerate `Fin 2` witness (`witness_lemma_stability_fin2`), squared spectral-norm stability
  penalty (Eq. (9)), steady-state DC-gain regularization
  (Eq. (10)) and linear DC-gain matrix $C(I - A)^{-1} B + D$ (`witness_dcGain_fin2`),
  and general inequality/equality constraint penalty functions (Section 3.1, Eq. (20)).
- **Sections 2.1.2–2.1.4 (`RnnAndRegularization.lean`, `RnnGroupLasso.lean`)**: Recurrent neural
  networks in residual and pure form built on `NeuralNetwork.ANN`, weighted $\ell_2$, $\ell_1$, and
  elastic-net regularization (Eq. (5)) using `Matrix.vecL1Norm` and
  `Matrix.vecL2NormSq`, group-Lasso regularization for state-order reduction
  (Eq. (6a)) and input-channel selection (Eq. (6b)) for both
  linear state-space models and residual RNNs with exact state-decoupling and input-invariance
  theorems, and the exact bridge identifying the linear state-order and input-channel penalties as
  instances of `groupLassoPenalty`.
- **Section 3 & Appendices A.2–A.4 (`L1Splitting.lean`, `GroupLassoSplitting.lean`)**:
  Bound-constrained positive/negative part splitting $x = y - z$ ($y, z \ge 0$) for
  $\ell_1$-regularized nonlinear programming with separable convex regularizers (**Lemma 2**,
  Eqs. (11)–(13), and Appendix A.2), elastic-net specialization
  and positive-definiteness of the split quadratic term $\rho(\|y\|_2^2 + \|z\|_2^2)$ (**Corollary 1**,
  Eqs. (14a)–(14b)), bound-constrained splitting $r(y + z)$ for convex regularizers that
  are coordinatewise sign-symmetric and nondecreasing on the nonnegative orthant (**Lemma 3**,
  Eqs. (15)–(18), and Appendix A.3), group-Lasso
  specialization including proofs of convexity, coordinatewise sign symmetry, and
  nonnegative-orthant monotonicity (**Corollary 2**, Eqs. (19a)–(19b), and Appendix A.4),
  one-sided directional derivatives on the nonnegative orthant contrasted
  with two-sided non-differentiability at the origin, partial subvector splitting, and
  non-degenerate $\mathbb{R}^2$ witnesses (including a genuinely non-separable two-coordinate group
  $J_0 = \{0, 1\}$).
- **Sections 3.1–3.2 (`BoxAndSaturation.lean`)**: Translation of parameter box constraints
  $x_{\min} \le x \le x_{\max}$ to bound constraints on the split variables $(y, z)$ under
  complementarity $y_i z_i = 0$ (including a formal counterexample and sharp formulation for the sign
  note at `main.tex:448`), hard state saturation $\mathrm{sat}(x, x_{\mathrm{sat}})$ with trajectory
  non-activation, and smooth soft-saturation $\mathrm{sat}_\gamma(x, x_{\mathrm{sat}})$ with
  $C^\infty$ smoothness, strict monotonicity, uniform approximation error bound
  $|\mathrm{sat}_\gamma(x, x_{\mathrm{sat}}) - \mathrm{sat}(x, x_{\mathrm{sat}})| \le
  (\log 2)/\gamma$, and limit $\lim_{\gamma \to +\infty} \mathrm{sat}_\gamma(x, x_{\mathrm{sat}})
  = \mathrm{sat}(x, x_{\mathrm{sat}})$.
- **Section 3.3, Section 4 & Appendix A.5 (`KalmanAndMetrics.lean`)**: Validation initial-state
  optimization (Eq. (21)), genuine Fréchet state Jacobians (`stateJacobian` via
  `fderiv ℝ`), multi-epoch forward Extended Kalman Filter (EKF) and backward Rauch–Tung–Striebel
  (RTS) smoother recursion (Algorithm 1, Appendix A.5) connected to `Matrix.kalmanGain`,
  `Matrix.kalmanCovUpdate`, and `Matrix.kalmanCovStep` with the Joseph stabilized covariance
  identity, symmetry and positive-semidefiniteness preservation for both EKF and RTS updates, and
  noiseless rollout fixed-point recovery; plus Section 4 single-output $R^2$ and multi-output
  average $\overline{R^2}$ quality-of-fit scores, canonical `NeuralNetwork.swish` calculus, and
  KUKA industrial robot benchmark parameter counts via `NeuralNetwork.ANN.paramCount` (including a
  formal refutation of the arithmetic note `1590 + 12 = 1650` at `main.tex:657-658`).

Two minor localized formalization notes in `arXiv:2403.03827v3` are logged with formal
counterexamples and repairs in `## Formalization Notes`. The empirical benchmark tables and runtime
plots in Section 4 (comparing numerical runs of `jax-sysid`, Sippy, and MATLAB System Identification
Toolbox on the Cascaded-Tanks, synthetic group-Lasso, stability-constrained linear system, and
KUKA KR300 industrial robot datasets) are floating-point experimental evaluations rather than formal
theorems.

## Module Structure

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2403_03827/StateSpace.lean` | Section 2 (Eqs. (1)–(4), (7)) | Residual and linear state-space models, constrained-to-condensed equivalence, positive linear systems, multi-experiment initial-state encoders |
| `Papers/arxiv_2403_03827/MatrixContraction.lean` | Section 2.3 (Eqs. (8)–(9)) & Appendix A.1 | Spectral-norm contraction sufficiency, Stein/Lyapunov contractive similarity lemma, spectral-norm stability penalty |
| `Papers/arxiv_2403_03827/MatrixSteinBridge.lean` | Sections 2.3–2.4 | Matrix-level Stein/Lyapunov, unit-disk spectrum, and $(I - A)$ invertibility bridges |
| `Papers/arxiv_2403_03827/StabilityLyapunov.lean` | Sections 2.3–2.4 | Asymptotic stability characterizations and invertible similarity transformations |
| `Papers/arxiv_2403_03827/StabilityConstraints.lean` | Section 2.3 (Eq. (8), Lemma 1) & Appendix A.1 | Contractive similarity transformation theorem (Lemma 1) |
| `Papers/arxiv_2403_03827/StabilityAndDCGain.lean` | Sections 2.3–2.4 (Eq. (10)), 3.1 (Eq. (20)) | Non-degenerate Lemma 1 witness, steady-state DC-gain regularization, linear DC-gain matrix, general constraint penalty |
| `Papers/arxiv_2403_03827/RnnAndRegularization.lean` | Sections 2.1.2–2.1.4 (Eqs. (5)–(6)) | Residual and pure RNNs (`NeuralNetwork.ANN`), weighted $\ell_2$/$\ell_1$/elastic-net regularization, linear state-order and input-channel group-Lasso |
| `Papers/arxiv_2403_03827/RnnGroupLasso.lean` | Section 2.1.4 (Eqs. (6a)–(6b)) | RNN state-order and input-channel group-Lasso decoupling/invariance theorems, bridge from linear group-Lasso to `groupLassoPenalty` |
| `Papers/arxiv_2403_03827/L1Splitting.lean` | Section 3 (Eqs. (11)–(14), Lemma 2, Corollary 1) & Appendix A.2 | Separable $\ell_1$ and elastic-net variable splitting, complementarity, subvector splitting, $\mathbb{R}^2$ witness |
| `Papers/arxiv_2403_03827/GroupLassoSplitting.lean` | Section 3 (Eqs. (15)–(19), Lemma 3, Corollary 2) & Appendices A.3–A.4 | Coordinatewise sign-symmetric and group-Lasso variable splitting, directional derivatives, subvector splitting, non-separable $\mathbb{R}^2$ witness |
| `Papers/arxiv_2403_03827/BoxAndSaturation.lean` | Sections 3.1–3.2 | Box constraints on split variables (with formalization note counterexample and repair), hard and soft state saturation |
| `Papers/arxiv_2403_03827/KalmanAndMetrics.lean` | Section 3.3 (Eq. (21)), Section 4 & Appendix A.5 (Algorithm 1) | Validation initial-state optimization, Fréchet-Jacobian EKF/RTS smoother, $R^2$ metrics, `NeuralNetwork.swish` calculus, robot benchmark counts |
| `Papers/arxiv_2403_03827.lean` | All | Top-level paper umbrella re-exporting all twelve modules |
