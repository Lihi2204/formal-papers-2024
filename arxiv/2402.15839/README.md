# Fast-Slow Neural Networks for Learning Singularly Perturbed Dynamical Systems

- **Authors**: Daniel A. Serino, Allen Alvarez Loya, Joshua W. Burby, Ioannis G. Kevrekidis, Qi Tang
- **Source**: `arXiv:2402.15839v3` (`math.DS`, May 14, 2025) — https://arxiv.org/abs/2402.15839
- **Lean Namespace**: `Papers.arxiv_2402_15839`
- **Root Module**: `Papers/arxiv-2402.15839.lean`

## Overview

This directory formalizes the mathematical definitions, neural-network architectures, universal
approximation theorems, diagonally implicit-explicit (IMEX) Runge–Kutta integration properties,
physics-informed training losses, and multiscale dynamical-systems examples of
*Fast-Slow Neural Networks for Learning Singularly Perturbed Dynamical Systems* (`arXiv:2402.15839v3`)
in Lean 4, supported by the reusable real Schur canonical form module
`PaperLib/Analysis/Matrix/RealSchurForm.lean`.

- **Axioms and external published theorems**: Every declaration compiles without `sorry` under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Only the two Section 2
  slow-manifold persistence and Fenichel straightening theorems
  (`FastSlowSystem.exists_slowManifold_locallyInvariant` and
  `FastSlowSystem.exists_fenichelNormalForm`) invoke the registered published theorem
  `Dynamics.fenichel_slowManifold_attracting` (N. Fenichel, *"Geometric singular perturbation
  theory for ordinary differential equations"*, *Journal of Differential Equations* **31**(1),
  53–98, 1979) from `PaperLib.Dynamics.SingularPerturbation.Persistence`. All other declarations —
  including `PaperLib/Analysis/Matrix/RealSchurForm.lean`, all Schur normal-form reduction and
  Lyapunov exponential-attraction theorems in `SchurNormalForm.lean`, all universal approximation
  theorems in Section 3, all IMEX integration and convergence theorems in Section 3.4, all loss
  characterizations in Section 4, all dynamical-systems theorems in Section 5, and all
  counterexample/sharpness theorems — depend solely on standard Lean axioms.
- **Diffeomorphism strengthening in Theorem 3.7**: In Section 3.1, Theorem 3.7 informally refers
  to "invertible maps"; in `CouplingFlowApproximation.lean`, `invertibleCouplingFlowNet_universal_approx`
  (and its simultaneous forward/inverse counterpart `invertibleCouplingFlowNet_universal_approx_symm`)
  formalizes and proves this for global `ContDiff ℝ 1` diffeomorphisms on $\mathbb{R}^M$ with
  $M \ge 2$ (using the `ContDiff ℝ 1` forward and inverse maps `(Φ, Φ_inv)`).
- **Unconditional proof of the Section 5.4 Lorenz '96 equilibrium-uniqueness conjecture**: In
  Section 5.4, the authors verify via Maple homotopy continuation for $J = 4, 5, 6$ that
  $y_j = \chi$ is the sole real solution to eq. (5.9) when $\chi \in (-1/2, 8/9)$, and state:
  *"We conjecture that there is only a single real-valued solution to (5.9) when
  $\chi \in (-1/2, 8/9)$ for $J > 6$."* In `MultiscaleLorenz96.lean`, we prove unconditionally via
  periodic cubic telescoping and a sharp quadratic shift inequality
  (`lorenz96FastSub_eq_zero_iff_const`) that $y_j = \chi$ is the **unique global real equilibrium**
  on $\mathbb{R}^J$ for **every** $J \ge 1$ and every $\chi \in (-1/2, 8/9)$, establishing the
  normal-stability theorem (`lorenz96_isNormallyStableOn_box`) unconditionally on
  $(-1/2, 8/9)^K \times \mathbb{R}^{JK}$ for all $K, J \ge 1$.
- **Source repairs**: Six boundary, dimension, and algebraic discrepancies in compiled statements of
  `arXiv:2402.15839v3` are documented in `README.md` (`## Formalization Notes`), each accompanied by a
  counterexample theorem under standard Lean axioms alongside the sharp repaired theorem(s) needed
  for all downstream results.
- **Empirical experiments and figures**: Hyperparameter schedules, Adam/Optax training settings, and
  empirical trajectory error plots in Section 4 and Section 5 are numerical experiments evaluating
  the exact ODE models, losses, and IMEX closures formalized in `FastSlowNetwork.lean` and
  `MultiscaleLorenz96.lean`.

## Module Architecture & Paper Correspondence

| Paper Section / Reference (`main.tex`) | Mathematical Content | Lean Module & Key Declarations (`namespace Papers.arxiv_2402_15839`) |
| :--- | :--- | :--- |
| §2, Prerequisite linear algebra | Real Schur block triangulation, canonical $(2,\dots,2,1,\dots,1)$ real Schur form, Blinn planar Hurwitz parameterization, and planar rational Lyapunov matrix | `PaperLib/Analysis/Matrix/RealSchurForm.lean`: `Matrix.exists_realSchurForm`, `Matrix.exists_canonicalRealSchurForm`, `Matrix.IsHurwitzStable`, `Matrix.lyapunov_eq_neg_one_hurwitzLyapunov2` |
| §2, Definitions 2.1–2.3, Lemmas 2.4–2.5, eqs. (2.1)–(2.4), (2.7) | Fast-slow ODEs on slow/fast timescales, coordinate splits (eq. 2.2), Hurwitz normal stability, Fenichel slow-manifold persistence, Fenichel normal form (eq. 2.4), Hadamard–Taylor expansion (eq. 2.7) | `FenichelNormalForm.lean`: `FastSlowSystem`, `FastSlowSystem.isSlowTrajectory_iff_isFastTrajectory_comp_mul`, `OriginalSingularSystem.ExhibitsFastSlowSplit`, `exists_exhibitsFastSlowSplit_witness`, `FastSlowSystem.IsNormallyStableOn`, `FastSlowSystem.exists_slowManifold_locallyInvariant`, `FastSlowSystem.exists_fenichelNormalForm`, `taylorExpansion_fenichel_matrix` |
| §2, Theorems 2.6–2.8, eqs. (2.5)–(2.6), (2.8) | Real Schur fast-slow normal form (eqs. 2.5–2.6), smooth Schur transformation ($N_y \le 2$, constant $D_y f$, and smooth-Schur-factor general $N_y$), $N_y = 3$ $C^1$ obstruction, slow-manifold reduction (eq. 2.8), Lyapunov exponential attraction, large-$\Delta$ counterexample | `SchurNormalForm.lean`: `SchurNormalFormData`, `exists_schurNormalForm_of_smoothSchurFactor`, `exists_schurNormalForm_of_le_two`, `exists_schurNormalForm_of_const_fastLinearization`, `erratum_thm_fsnn_nonsmooth_schur_fin3`, `SchurNormalFormData.exponential_attraction_to_slowManifold`, `erratum_thm_attraction_large_delta_equilibrium` |
| §3.1, Definitions 3.3, 3.5–3.6, Theorem 3.4, eqs. (3.2)–(3.7) | Bi-Lipschitz affine transformation (bLAT) layers, Lipschitz ($L$) and bi-Lipschitz ($L^{-1}, L$ for $N \le M$) bounds, $N > M$ rectangular counterexample, affine coupling flow layers ($M \ge 2$), invertible coupling flow networks | `CouplingFlowNetwork.lean`: `BLATLayer`, `BLATLayer.lipschitzWith`, `BLATLayer.biLipschitzWith_of_le`, `BLATLayer.square_biLipschitzWith`, `erratum_thm_blat_not_antilipschitz_of_gt`, `AffineCouplingFlowLayer`, `erratum_def_coupling_dim_one`, `InvertibleCouplingFlowNet`, `MLPInvertibleCouplingFlowNet`, `affineMLPFlowNet` |
| §3.1, Theorem 3.7 flow discretization gadgets | Exact realization of permutations, sign flips, shears, and general $GL_M(\mathbb{R})$ maps by MLP coupling flows; $O(\Delta t^{3/2})$ single-step $\tanh$ ridge-flow gadgets | `CouplingFlowGadget.lean`: `ridgeSumGadget`, `ridgeSumGadget_error_bound` |
| §3.1, Theorem 3.7 | Universal approximation of global `ContDiff ℝ 1` diffeomorphisms on $\mathbb{R}^M$ ($M \ge 2$) on compact subsets by `MLPInvertibleCouplingFlowNet`, and simultaneous uniform approximation of $\Phi$ and $\Phi^{-1}$ | `CouplingFlowApproximation.lean`: `MLPInvertibleCouplingFlowNet.continuous_eval`, `invertibleCouplingFlowNet_universal_approx`, `invertibleCouplingFlowNet_universal_approx_symm` |
| §3.2–3.3, Definitions 3.8, 3.10, Theorems 3.9, 3.11, eqs. (3.8)–(3.19) | Negative real Schur block parameterization, boundary singularity counterexample, canonical Hurwitz Schur surjectivity and MLP universal approximation, $N_y = 3$ block-order counterexample, low-rank bilinear SVD error and MLP universal approximation | `SchurBilinearNetwork.lean`: `NegativeSchurParams`, `negativeSchurMatrix_isCanonical_and_hurwitz`, `erratum_sec_schur_boundary_singular`, `surjective_negativeSchurMatrix_canonicalHurwitz`, `exists_negativeSchur_mlp_approx`, `erratum_thm_negativeSchur_fin3_block_order`, `LowRankBilinearNet`, `lowRankBilinearNet_svd_approx`, `exists_stateDependent_lowRankBilinear_mlp_approx` |
| §3.4, eqs. (3.19)–(3.22) | Diagonally implicit-explicit Runge–Kutta Butcher tableaus (IMEX Euler and Pareschi–Russo 2-stage SSP), unconditional invertibility of $I - \gamma T(x)$ for Hurwitz $T(x)$ and $\gamma \ge 0$, stage existence/uniqueness, exact slow-manifold invariance $y_0 = 0 \implies y_n = 0$ | `IMEXIntegration.lean`: `IMEXButcherTableau`, `imexEulerTableau`, `pareschiRussoTableau`, `isUnit_one_sub_smul_of_isHurwitzStable`, `imexStages`, `isIMEXStageSolution_iff_eq_imexStages`, `imexStep`, `imexRollout`, `imexStep_zero_fast`, `imexRollout_zero_fast` |
| §3.4, IMEX stability & global convergence | Perturbed-model discrete Grönwall rollout error bound on compact trajectory tubes and global $\Delta t_n \to 0$ convergence for consistent IMEX tableaus | `IMEXConvergence.lean`: `imexRollout_approx_trajectory`, `imexRollout_consistent_convergence` |
| §3.0 & §4, Definition 3.1, Theorem 3.2, eqs. (3.1), (4.1)–(4.4) | Complete `FSNNModel` architecture, `predictSeries`, slow-manifold closure `predictSlowClosureSeries`, end-to-end FSNN universal trajectory approximation theorem and non-vacuity witness; trapezoidal integration losses $\mathcal{L}_{\mathrm{system}}, \mathcal{L}_{\mathrm{fast}}, \mathcal{L}_{\mathrm{slow}}, \mathcal{L}_{\mathrm{manifold}}, \mathcal{L}$ | `FastSlowNetwork.lean`: `FSNNModel`, `FSNNModel.predictSeries`, `FSNNModel.predictSlowClosureSeries`, `FSNNModel.predictSeries_eq_slowClosure_of_projFast_zero`, `fsnn_universal_approx`, `fsnn_universal_approx_const_fastLinearization`, `exists_fsnn_universal_approx_witness`, `fsnnTotalLoss`, `fsnnTotalLoss_nonneg`, `fsnnTotalLoss_eq_zero_iff` |
| §5.2–5.5, Theorems 5.1–5.2, eqs. (5.1)–(5.19), Table 1 | §5.2 nonlinear attracting slow manifold; §5.3 Grad moment symmetric traceless tensor, 1D Fourier fast eigenvalues $\{-1, -2/3\}$, and Euler slow closure; §5.4 multiscale Lorenz '96 rescaling, unconditional equilibrium uniqueness on $(-1/2, 8/9)$ for all $J \ge 1$, normal stability, $J = 4$ interval $(-1/2, 1)$ & Fourier angle erratum, Lyapunov energy decay; §5.5 Abraham–Lorentz runaway vs reverse-time Hurwitz stability, eq. (5.17) $\frac{2}{3}$ vs $\frac{3}{2}$ erratum, and tokamak poloidal-flux identity | `MultiscaleLorenz96.lean`: `toyFastSlowSystem_isNormallyStable`, `symTracelessTensor3_isSymm_and_trace_zero`, `gradFastBlock_eigenvalues_and_hurwitz`, `gradFourierMatrix_slowManifold_eq_euler`, `lorenz96_rescaling_iff`, `lorenz96FastSub_eq_zero_iff_const`, `lorenz96_isNormallyStableOn_box`, `lorenz96_fin4_wider_stability`, `erratum_eq_lorenz96_fourier_angle`, `lorenz96_energy_decay`, `abrahamLorentz_reverse_iff_forward`, `abrahamLorentz_fast_spectrum_stability`, `erratum_eq_abrahamLorentz_expansion_coeff`, `tokamakField_eq_poloidalFlux` |

## Formalization Notes

- **Title**: *Fast-Slow Neural Networks for Learning Singularly Perturbed Dynamical Systems*
- **Authors**: Daniel A. Serino, Allen Alvarez Loya, Joshua W. Burby, Ioannis G. Kevrekidis, Qi Tang
- **Pinned Version**: `arXiv:2402.15839v3` (`math.DS`, May 14, 2025; `main.tex`)

All items below concern compiled mathematical statements in `main.tex` that require a refined
hypothesis or algebraic correction under the paper's standing assumptions. In each case, we provide
both a counterexample theorem under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and the repaired theorem(s) supporting all downstream results in `Papers/arxiv-2402.15839/`.

---

### 1. Real Schur Fast-Slow Normal Form Theorem (Section 2, Theorem 2.6): Smooth Real Schur Factorization for $N_y \ge 3$

- **Compiled statement**: Theorem 2.6 asserts that every smooth normally stable fast-slow system
  admits a smooth coordinate transformation into the real Schur fast-slow normal form (eqs.
  2.5–2.6), in which the fast linear part $T(x)$ is in real Schur form and $C^r$ ($r \ge 1$) in
  $x$. Its proof applies pointwise orthogonal real Schur factorization
  $A(\tilde{x}, 0, 0) = Q(\tilde{x}) T(\tilde{x}) Q(\tilde{x})^{\mathsf{T}}$ and differentiates
  $Q(\tilde{x})^{\mathsf{T}}$ with respect to $\tilde{x}$.
- **Why a smoothness guard is needed for $N_y \ge 3$**: Pointwise real Schur orthogonal factors
  $Q(x) \in O(N_y)$ need not admit any $C^1$ selection across eigenvalue branches when $N_y \ge 3$.
  Specifically, for the $C^\infty$ Hurwitz companion-perturbed family
  $$A(x) = \begin{pmatrix} -2 & 1 & 0 \\ 0 & -2 & 1 \\ \frac{x}{1 + x^2} & 0 & -2 \end{pmatrix}, \qquad x \in \mathbb{R},$$
  every $3 \times 3$ real Schur form has at least one $1 \times 1$ block at $(0, 0)$ or $(2, 2)$
  equal to the unique real eigenvalue $-2 + \bigl(\frac{x}{1 + x^2}\bigr)^{1/3}$, whose cube-root
  cusp at $x = 0$ prevents $T(z)_{0,0}$ and $T(z)_{2,2}$ from both being differentiable at $z_0$
  under any $C^1$ slow-coordinate diffeomorphism $\varphi^{-1}$ with $\varphi^{-1}(z_0) = 0$ and
  $(\varphi^{-1})'(z_0) \ne 0$.
- **Lean counterexample & repaired theorems**:
  - Counterexample (`0` external axioms): `Papers.arxiv_2402_15839.erratum_thm_fsnn_nonsmooth_schur_fin3`
    (`Papers/arxiv-2402.15839/SchurNormalForm.lean`).
  - Repaired theorems:
    1. `Papers.arxiv_2402_15839.exists_schurNormalForm_of_smoothSchurFactor` — general $N_y$ under
       a smooth orthogonal Schur factor $Q \in C^{r+1}(V_x, O(N_y))$ on the straightened fast
       Jacobian.
    2. `Papers.arxiv_2402_15839.exists_schurNormalForm_of_le_two` — unconditional Theorem 2.6
       when $N_y \le 2$ (where $N_y \times N_y$ is already a single $1 \times 1$ or $2 \times 2$
       real Schur block with $Q(x) = I_{N_y}$).
    3. `Papers.arxiv_2402_15839.exists_schurNormalForm_of_const_fastLinearization` — unconditional
       Theorem 2.6 for arbitrary $N_y$ when the fast linearization on the critical manifold
       is independent of $x$ (covering Grad's moment system in §5.3 and Abraham–Lorentz dynamics in
       §5.5).

---

### 2. Exponential Attraction Theorem (Section 2, Theorem 2.8): Local vs. Global Perturbation Basin $\Delta$

- **Compiled statement**: Theorem 2.8 quantifies exponential attraction to the slow manifold
  $M = \{y = 0\}$ *"for $|y| \le \Delta$, where $\Delta > 0$"*.
- **Why $\Delta$ must be sufficiently small**: In the normal form (eqs. 2.5–2.6), the quadratic fast
  term $B(x, y, \epsilon)(y, y)$ can create a second critical point away from $y = 0$. For the
  scalar system $\dot{x} = 0$, $\dot{y} = -y + y^2$, the origin $y = 0$ has Hurwitz eigenvalue
  $-1 < 0$, yet at $y(t) \equiv 1$ ($|y(t)| \le 1$) the trajectory is stationary with
  $\mathrm{dist}((x(t), y(t)), M) = 1$ for all $t \ge 0$, which cannot decay exponentially to $0$.
- **Lean counterexample & repaired theorems**:
  - Counterexample (`0` external axioms):
    `Papers.arxiv_2402_15839.erratum_thm_attraction_large_delta_equilibrium`
    (`Papers/arxiv-2402.15839/SchurNormalForm.lean`).
  - Repaired theorem: `Papers.arxiv_2402_15839.SchurNormalFormData.exponential_attraction_to_slowManifold`
    establishes uniform Lyapunov exponential decay for sufficiently small $\Delta \in (0, \Delta_0)$
    and $\epsilon \in (0, \epsilon_1)$ on compact slow sets.

---

### 3. Section 3.1 bLAT, Coupling Layer, and Coupling Flow Approximation (Definitions 3.3 & 3.5, Theorems 3.4 & 3.7): Rectangular bLAT ($N > M$), Coupling Split ($M \ge 2$), and $C^1$-Diffeomorphism Strengthening

- **Compiled statements**:
  1. Definition 3.3 defines $f : \mathbb{R}^N \to \mathbb{R}^M$, $f(x) = U \Sigma V^{\mathsf{T}} x + b$
     for arbitrary $N, M$ with $r = \min(M, N)$, and Theorem 3.4 states that forward (and when
     $M = N$, inverse) bLAT layers are $L$-bi-Lipschitz.
  2. Definition 3.5 partitions $x = (x_1, x_2) \in \mathbb{R}^d \times \mathbb{R}^{M - d}$ with
     $1 \le d < M$.
  3. Theorem 3.7 states that the invertible coupling flow network is a universal approximator for
     "invertible maps".
- **Why $N \le M$ is required for the lower bi-Lipschitz bound, $M \ge 2$ for coupling splits, and $C^1$-diffeomorphism regularity for Theorem 3.7**:
  1. When $N > M$, $\mathrm{rank}(U \Sigma V^{\mathsf{T}}) \le M < N$, so $V^{\mathsf{T}}$ has a
     nontrivial kernel and $f$ cannot be injective or anti-Lipschitz. Within coupling flow networks
     (Definition 3.6), outer bLAT layers are square ($M = N$) and therefore genuinely
     $L$-bi-Lipschitz in both directions.
  2. A nontrivial split $1 \le d < M$ exists if and only if $M \ge 2$ (automatic for FSNN whenever
     $N_x + N_y \ge 2$).
  3. `invertibleCouplingFlowNet_universal_approx` (and `invertibleCouplingFlowNet_universal_approx_symm`)
     strengthens Theorem 3.7's informal "invertible maps" to global `ContDiff ℝ 1` diffeomorphisms
     $(\Phi, \Phi_{\mathrm{inv}})$ on $\mathbb{R}^M$ ($M \ge 2$).
- **Lean counterexamples & repaired theorems**:
  - Counterexamples (`0` external axioms):
    `Papers.arxiv_2402_15839.erratum_thm_blat_not_antilipschitz_of_gt` and
    `Papers.arxiv_2402_15839.erratum_def_coupling_dim_one`
    (`Papers/arxiv-2402.15839/CouplingFlowNetwork.lean`).
  - Repaired theorems: `Papers.arxiv_2402_15839.BLATLayer.lipschitzWith` proves the upper
    $L$-Lipschitz bound for **all** $(N, M)$, and
    `Papers.arxiv_2402_15839.BLATLayer.biLipschitzWith_of_le` /
    `Papers.arxiv_2402_15839.BLATLayer.square_biLipschitzWith` prove the $L$-bi-Lipschitz bounds
    whenever $N \le M$ (and for $f^{-1}$ when $M = N$).

---

### 4. Section 3.2 Negative Schur Parameterization (Definition 3.8 & Theorem 3.9, eqs. 3.8–3.13): Boundary Singularity and Block Order

- **Compiled statements**:
  1. Equation (3.10) permits the non-strict inequality $|R| \ge |r|$ with $R < 0$ in Blinn's
     $2 \times 2$ block $\mathcal{M}(R, r, \theta, \phi)$ (eq. 3.9), and the unconstrained
     implementation map (eq. 3.13) sets
     $$R = -|\bar{r}| e^{|\bar{R}|}, \quad r = \bar{r}, \quad \theta = \frac{\pi}{2}\tanh(\bar{\theta}), \quad \phi = \bar{\phi}.$$
  2. Definition 3.8 (eq. 3.8) and Theorem 3.9 place all $2 \times 2$ blocks above a single trailing
     $1 \times 1$ block when $N_y$ is odd and state that this parameterizes the set of Hurwitz real
     Schur forms.
- **Why strict inequality $|R| > |r|$ and canonical block ordering are needed**:
  1. Since $\det(\mathcal{M}(R, r, \theta, \phi)) = R^2 - r^2$, on the boundary $|R| = |r|$
     (attained in eq. 3.13 for **every** $(\bar{r}, \bar{\theta}, \bar{\phi})$ when $\bar{R} = 0$,
     giving $R = -|\bar{r}|$), $\det(\mathcal{M}) = 0$; likewise at $\bar{r} = 0$, eq. (3.13) gives
     $R = 0, r = 0$ and $\mathcal{M} = 0$ (moreover $|\bar{r}|$ and $|\bar{R}|$ are
     non-differentiable at $0$). In both cases $0$ is an eigenvalue and Hurwitz stability fails.
  2. For $N_y = 3$, a Hurwitz real Schur matrix of block shape $(1, 2)$ with leading $1 \times 1$
     entry and trailing irreducible $2 \times 2$ complex-eigenvalue block has $T_{2,1} \ne 0$ and
     cannot literally equal any canonical $(2, 1)$-grouped matrix (which forces $T_{2,1} = 0$),
     although it is orthogonally similar to a canonical $(2, 1)$ Hurwitz real Schur matrix.
- **Lean counterexamples & repaired theorems**:
  - Counterexamples (`0` external axioms): `Papers.arxiv_2402_15839.erratum_sec_schur_boundary_singular`
    and `Papers.arxiv_2402_15839.erratum_thm_negativeSchur_fin3_block_order`
    (`Papers/arxiv-2402.15839/SchurBilinearNetwork.lean`).
  - Repaired parameterization & theorem: `strictUnconstrainedBlinnBlock` and `NegativeSchurParams`
    use the $C^\infty$ unconstrained map $R = -\sqrt{\bar{r}^2 + e^{2\bar{R}}} < -|\bar{r}|$,
    $r = \bar{r}$, $\theta = \frac{\pi}{2}\tanh(\bar{\theta})$, $\phi = \bar{\phi}$ (and
    $-e^{\bar{\lambda}} < 0$ for an odd trailing $1 \times 1$ block), which has determinant
    $e^{2\bar{R}} > 0$ and strict Hurwitz stability for **all** parameter vectors
    (`Papers.arxiv_2402_15839.negativeSchurMatrix_isCanonical_and_hurwitz`), surjects onto all
    canonical $(2,\dots,2,1,\dots,1)$ Hurwitz real Schur matrices
    (`Papers.arxiv_2402_15839.surjective_negativeSchurMatrix_canonicalHurwitz`), and yields
    universal MLP approximation on compact sets
    (`Papers.arxiv_2402_15839.exists_negativeSchur_mlp_approx`).

---

### 5. Section 5.4: Fourier Wavenumber Angle $\xi_j$ in Lorenz '96 Eigenvalues

- **Compiled statement**: Following the correct discrete Fourier eigenvalue formula in Section 5.4,
  $$\lambda_j = -1 - \chi\left(e^{i j 4\pi / J} - e^{-i j 2\pi / J}\right),$$
  the text writes $\mathrm{Re}(\lambda_j) = -1 - \chi(\cos(4\xi_j) - \cos(2\xi_j))$
  with $\xi_j = 4\pi j / J$.
- **Correction**: Setting $\xi_j = 4\pi j / J$ makes $4\xi_j = 16\pi j / J$ and $2\xi_j = 8\pi j / J$
  (an extra factor of $4$); for $J = 4, j = 1, \chi = 1$, that formula evaluates to $-1$ whereas the
  true circulant Jacobian $C_4(1)$ has zero row sums and eigenvalue $\lambda_1 = 0$. The intended
  half-angle is $\xi_j = \pi j / J$ (so $4\xi_j = 4\pi j / J$ and $2\xi_j = 2\pi j / J$). This typo
  does not affect the supremum/infimum of $\cos(2\theta) - \cos\theta$ on $[0, 2\pi]$ or Theorem 5.1.
- **Lean counterexample & repaired theorems**:
  - Discrepancy witness (`0` external axioms): `Papers.arxiv_2402_15839.erratum_eq_lorenz96_fourier_angle`
    (`Papers/arxiv-2402.15839/MultiscaleLorenz96.lean`).
  - Theorem 5.1 & $J = 4$ spectrum: `Papers.arxiv_2402_15839.lorenz96CirculantJacobian_isHurwitzStable`,
    `Papers.arxiv_2402_15839.lorenz96_isNormallyStableOn_box`, and
    `Papers.arxiv_2402_15839.lorenz96_fin4_wider_stability`.

---

### 6. Section 5.5, Equation (5.17): First-Order Abraham–Lorentz Slow-Manifold Coefficient

- **Compiled statement**: For the reverse-time rescaled Abraham–Lorentz system (eq. 5.16),
  $\frac{d\mathbf{x}}{dt_-} = -\frac{2}{3}\epsilon\mathbf{v}$, $\frac{d\mathbf{v}}{dt_-} = -\frac{2}{3}\epsilon\mathbf{a}$,
  $\frac{d\mathbf{a}}{dt_-} = -\mathbf{a} + \zeta(\mathbf{v} \times \mathbf{B}(\mathbf{x}))$ (equivalently
  along forward-time invariance $\frac{d\mathbf{a}}{dt} = \mathbf{a} - \zeta(\mathbf{v} \times \mathbf{B}(\mathbf{x}))$
  with $\frac{d\mathbf{x}}{dt} = \frac{2}{3}\epsilon\mathbf{v}, \frac{d\mathbf{v}}{dt} = \frac{2}{3}\epsilon\mathbf{a}$)
  and $\zeta = \pm 1$, eq. (5.17) writes the first-order slow-manifold asymptotic expansion as
  $$\mathbf{a}^*(\mathbf{x}, \mathbf{v}) = \zeta(\mathbf{v} \times \mathbf{B}(\mathbf{x})) +
    \epsilon \frac{3}{2}\bigl((\mathbf{v} \times \mathbf{B}(\mathbf{x})) \times \mathbf{B}(\mathbf{x})\bigr) + O(\epsilon^2).$$
- **Correction**: Differentiating $\mathbf{a}_0(\mathbf{x}, \mathbf{v}) = \zeta(\mathbf{v} \times \mathbf{B}(\mathbf{x}))$
  along $\dot{\mathbf{v}} = \frac{2}{3}\epsilon\mathbf{a}_0 + O(\epsilon^2)$ (for uniform $\mathbf{B}_0$,
  with the additional convective derivative $\frac{2}{3}\zeta(\mathbf{v} \times (D\mathbf{B}(\mathbf{x})\,\mathbf{v}))$
  when $\mathbf{B}(\mathbf{x})$ varies spatially) and matching $\dot{\mathbf{a}} = \mathbf{a}_1 \epsilon + O(\epsilon^2)$
  gives the $O(\epsilon)$ radiation-damping coefficient $\frac{2}{3}\zeta^2 = \frac{2}{3}$ rather than
  its reciprocal $\frac{3}{2}$.
- **Lean counterexample & repaired theorem**:
  - Exact $\kappa = \frac{2}{3}$ first-order slow-manifold invariance and $\kappa = \frac{3}{2}$
    nonzero residual witness (`0` external axioms):
    `Papers.arxiv_2402_15839.erratum_eq_abrahamLorentz_expansion_coeff`
    (`Papers/arxiv-2402.15839/MultiscaleLorenz96.lean`).

## Source & Attribution

- **Original Work Title**: *"Fast-Slow Neural Networks for Learning Singularly Perturbed Dynamical Systems"*
- **Authors / Creators**: Daniel A. Serino, Allen Alvarez Loya, Joshua W. Burby, Ioannis G. Kevrekidis, Qi Tang
- **Copyright**: Copyright (c) 2025 Daniel A. Serino, Allen Alvarez Loya, Joshua W. Burby, Ioannis G. Kevrekidis, Qi Tang
- **Source Preprint**: `arXiv:2402.15839v3` (May 14, 2025), https://arxiv.org/abs/2402.15839
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)
  - Canonical License Summary: https://creativecommons.org/licenses/by/4.0/ (`http://creativecommons.org/licenses/by/4.0/`)
  - Full Legal Code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: In accordance with Section 5 of the CC BY 4.0 license
  (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is" and
  "as-available", without representations or warranties of any kind, whether express, implied,
  statutory, or otherwise.
- **Adaptation & Modifications Notice**: This directory and `Papers/arxiv-2402.15839.lean` constitute
  an AI-generated Lean 4 formalization and mathematical documentation adapted from the CC BY 4.0
  LaTeX source of `arXiv:2402.15839v3`. Mathematical
  definitions, statements, and proofs have been translated into machine-checked Lean 4 declarations,
  with boundary conditions and algebraic repairs documented in `README.md` (`## Formalization Notes`).
- **No Endorsement**: Nothing in this adaptation constitutes or may be construed as permission to
  assert or imply that this formalization is connected with, sponsored by, or endorsed by the
  original authors or licensors.
