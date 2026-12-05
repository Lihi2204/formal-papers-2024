# Data/Moment-Driven Approaches for Fast Predictive Control of Collective Dynamics (`arXiv:2402.15611`)

Lean 4 formalization of Giacomo Albi, Sara Bicego, Michael Herty, Yuyang Huang, Dante Kalise, and Chiara Segala, *"Data/moment-driven approaches for fast predictive control of collective dynamics"* (`arXiv:2402.15611`, `main_preprint.tex`).

## Formalization Notes

Notes on compiled mathematical statement discrepancies in Giacomo Albi, Sara Bicego, Michael Herty, Yuyang Huang, Dante Kalise, and Chiara Segala, *"Data/moment-driven approaches for fast predictive control of collective dynamics"* (`arXiv:2402.15611`, `main_preprint.tex`).

### 1. Section 2, Eq. (5) (lines 138–140): Velocity Drift and Adjoint Signs

- **Source statement**: Eq. (5) writes the state velocity ODE as $\dot{v}_i = \frac{1}{N} \sum_{j=1}^N \frac{v_i - v_j}{1 + \|x_i - x_j\|^2} + u_i$ and the adjoint velocity ODE as $\dot{q}_i = -\frac{1}{N} \sum_{j=1}^N \frac{q_j - q_i}{1 + \|x_i - x_j\|^2} - \frac{2}{N}(\bar{v} - v_i) + p_i$.
- **Note**: Comparing with the controlled Cucker-Smale dynamics in Eq. (3) (line 125), the alignment term has $v_j - v_i$ rather than $v_i - v_j$. Furthermore, differentiating the Pontryagin Hamiltonian $H = \sum_i \langle p_i, v_i \rangle + \sum_i \langle q_i, \dot{v}_i \rangle + \frac{1}{N} \sum_i (\|\bar{v} - v_i\|^2 + \gamma \|u_i\|^2)$ with respect to $v_i$ via $\dot{q}_i = -\partial_{v_i} H$ yields $+\frac{2}{N}(\bar{v} - v_i) - p_i$ rather than $-\frac{2}{N}(\bar{v} - v_i) + p_i$.
- **Formalization**: `IsCuckerSmalePMPExtremal` in [`OptimalControlCollective.lean`](Papers/arxiv_2402_15611/OptimalControlCollective.lean) uses the consistent alignment drift $v_j - v_i$ and adjoint signs $+\frac{2}{N}(\bar{v} - v_i) - p_i$.

### 2. Section 2.1, Eq. (10) (line 171): Quadratic Gradient Coefficient in Finite-Horizon HJB

- **Source statement**: Eq. (10) writes the finite-horizon HJB PDE as $\partial_t V(t, \mathbf{s}) - \frac{N}{2\gamma} \nabla V(t, \mathbf{s})^\top g(\mathbf{s}) g^\top(\mathbf{s}) \nabla V(t, \mathbf{s}) + \nabla V(t, \mathbf{s})^\top f(\mathbf{s}) + \ell(\mathbf{s}) = 0$.
- **Note**: Substituting the minimizing feedback control $\mathbf{u}^*(t, \mathbf{s}) = -\frac{N}{2\gamma} g^\top(\mathbf{s}) \nabla V(t, \mathbf{s})$ from Eq. (11) (line 175) into $\min_{\mathbf{u}} \left\{ \frac{\gamma}{N}\|\mathbf{u}\|_2^2 + \nabla V^\top g \mathbf{u} \right\}$ yields $\frac{\gamma}{N} \cdot \frac{N^2}{4\gamma^2} \|g^\top \nabla V\|_2^2 - \frac{N}{2\gamma} \|g^\top \nabla V\|_2^2 = -\frac{N}{4\gamma} \nabla V^\top g g^\top \nabla V$ (with denominator $4\gamma$ rather than $2\gamma$).
- **Formalization**: `finiteHorizonHJBHamiltonian_min` in [`OptimalControlCollective.lean`](Papers/arxiv_2402_15611/OptimalControlCollective.lean) proves the exact minimized Hamiltonian identity with coefficient $-\frac{N}{4\gamma}$.

### 3. Section 2.2, Eq. (14) (line 200): Sign of Pontryagin Optimal Control

- **Source statement**: Eq. (14) writes $\mathbf{u}^*(t) = \partial_{\mathbf{u}} H(t, \mathbf{s}^*, \mathbf{u}^*, \mathbf{r}^*) = \frac{N}{2\gamma} g^\top(\mathbf{s}^*(t)) \mathbf{r}^*(t)$.
- **Note**: Minimizing $H(t, \mathbf{s}, \mathbf{u}, \mathbf{r}) = (f(\mathbf{s}) + g(\mathbf{s})\mathbf{u})^\top \mathbf{r} + \ell(\mathbf{s}) + \frac{\gamma}{N}\|\mathbf{u}\|_2^2$ with respect to $\mathbf{u}$ sets $\partial_{\mathbf{u}} H = g(\mathbf{s})^\top \mathbf{r} + \frac{2\gamma}{N}\mathbf{u} = 0$, giving $\mathbf{u}^*(t) = -\frac{N}{2\gamma} g^\top(\mathbf{s}^*(t)) \mathbf{r}^*(t)$ with a minus sign (matching Eq. (6) and Eq. (11)).
- **Formalization**: `finiteHorizonHJBHamiltonian_minimizer_le` and `cuckerSmale_pmp_optimal_control` in [`OptimalControlCollective.lean`](Papers/arxiv_2402_15611/OptimalControlCollective.lean) prove global minimization at $\mathbf{u}^* = -\frac{N}{2\gamma} g^\top \mathbf{r}$.

### 4. Section 2.3, Eqs. (25)–(29) (lines 265–292): Semilinearization Indexing and Scaling

- **Source statement**: For $N$ agents in $\mathbb{R}^d$ ($n = dN$), Eq. (26) writes $A(\mathbf{s})$ with blocks $\mathbb{O}_{2n}, \mathbb{I}_{2n}$ and $\tilde{A}_{ij}(\mathbf{s})$ supported only on $j = i \pm 1$ and $j = i$ with diagonal $-a(\|x_j - x_i\|)$ and without the $1/N$ factor, while Eq. (29) writes $Q = \mathbb{I}_n + C^\top C - 2C$ and $R = \frac{\gamma}{N}\mathbb{I}_n$.
- **Note**: The phase-space dimension is $2n = 2dN$ (so the position and velocity blocks have size $n \times n$, not $2n \times 2n$), all-to-all Cucker-Smale alignment requires off-diagonal entries $\frac{1}{N} a(\|x_j - x_i\|)$ for all $j \neq i$ and diagonal $-\frac{1}{N}\sum_{k \neq i} a(\|x_k - x_i\|)$ (as shown for $N = 2, d = 2$ by `errata_semilinear_odd_even_disproof`), and matching Eq. (4) scales $Q$ by $\frac{1}{N}$.
- **Formalization**: `cuckerSmaleSemilinearVelMat`, `cuckerSmale_semilinear_vel_drift`, and `cuckerSmale_vel_variance_eq_quadForm` in [`OptimalControlCollective.lean`](Papers/arxiv_2402_15611/OptimalControlCollective.lean) establish the exact semilinear velocity coupling and quadratic consensus weight identities.

### 5. Section 4.1, Proposition 1 (unnumbered display on line 413 and Eqs. (34)–(35), lines 410–423): Mean-Field Riccati Ansatz Scaling

- **Source statement**: The unnumbered display on line 413 sets $(K_{22})_{ij} = \delta_{ij} N k_d(t) + (1 - \delta_{ij}) N^2 k_o(t)$ in the Riccati equation (Eq. (34)) $-\dot{K}_{22} = K_{22} P + P K_{22} - \frac{N}{\gamma} K_{22}^2 + \mathbb{I}_N$, and Proposition 1 states Eqs. (35a)–(35b) for $(k_d, k_o)$ with parameter $\nu$.
- **Note**: With the $N, N^2$ scaling from line 413, substituting $K_{22}$ into Eq. (34) does not produce Eqs. (35a)–(35b) (verified by `errata_prop1_literal_ansatz_disproof` for $N = 2, \bar{p} = \nu = k_d = k_o = 1$). Under the mean-field scaling $(K_{22})_{ij} = \delta_{ij} \frac{k_d(t)}{N} + (1 - \delta_{ij}) \frac{k_o(t)}{N^2}$ with running state cost $\frac{1}{N}\mathbb{I}_N$ and control weight $\frac{\nu}{N}\mathbb{I}_N$, the matrix Riccati equation reduces identically to Eqs. (35a)–(35b) and yields Eq. (36).
- **Formalization**: `riccati_ansatz_iff_kd_ko` and `riccati_feedback_eq_kd_ko` in [`MomentDrivenRiccati.lean`](Papers/arxiv_2402_15611/MomentDrivenRiccati.lean) prove the exact equivalence for all $N \ge 2$, alongside `errata_prop1_literal_ansatz_disproof`.

### 6. Section 4.2, Proposition 2 (unnumbered displays, lines 447–459): Lower-Bound Damping Factor

- **Source statement**: Proposition 2 (unnumbered displays in Section 4.2) states $\sigma^2[g^0] e^{-2\beta t} (1 - B^+_\beta(0, t))^2 \le \sigma^2[g](t) \le \sigma^2[g^0] e^{2\alpha t} (1 + B^-_\alpha(0, t))^2$, where $B^\pm_c(t_0, t) = \frac{1}{\nu} \int_{t_0}^{t - t_0} \eta(s - t_0) k_d(s) e^{\pm c(s - t_0)}\,ds$ and $\eta(\tau) = \exp(-2\bar{p}\tau - \frac{1}{\nu}\int_0^\tau k_d(r)\,dr)$.
- **Note**: Because $\eta(\tau)$ includes the $-2\bar{p}\tau$ factor and $B^+_\beta$ multiplies by $e^{+\beta s}$, the lower bound $\sigma^2[g^0] e^{-2\beta t}(1 - B^+_\beta(0, t))^2$ can exceed $\sigma^2[g](t)$. For $a \equiv 1$ ($\alpha = 0, \beta = 1$), $\bar{p} = 1$, $\nu = 1$, $k_d \equiv 1$, and $\sigma^2(0) = 1$, we have $\sigma^2(1) = e^{-4}$, whereas $B^+_1(0, 1) = \frac{1 - e^{-2}}{2}$ gives $e^{-2}(1 - B^+_1(0, 1))^2 = e^{-2}(\frac{1 + e^{-2}}{2})^2 > e^{-4}$ (verified by `errata_prop2_lower_bound_disproof`). Using the unshifted Riccati damping factor $\eta_0(\tau) = \exp(-\frac{1}{\nu}\int_0^\tau k_d(r)\,dr)$ at $c = 0$ gives $1 - B^+_{0,0}(0, t) = \exp(-\frac{1}{\nu}\int_0^t k_d(r)\,dr)$, restoring the valid Gronwall lower bound. In addition, the upper integration limit $t - t_0$ in the unnumbered $B^\pm_c(t_0, t)$ display (and in the unnumbered $\Delta_\sigma(t_0, t)$ display of Section 4.3) is formalized as $t_0..t$ in `mdpcBoundIntegralSigned` and `mdpcRepairedLowerIntegral` so that `mdpcVarianceGap` is consistent for $t_0 > 0$.
- **Formalization**: `meanFieldVelVariance_upper_bound`, `meanFieldVelVariance_repaired_lower_bound`, and `errata_prop2_lower_bound_disproof` in [`MomentDrivenMPC.lean`](Papers/arxiv_2402_15611/MomentDrivenMPC.lean) formalize the upper bound, the repaired lower bound, and the counterexample.

## Source & Attribution

- **Title**: *Data/moment-driven approaches for fast predictive control of collective dynamics*
- **Author(s)**: Giacomo Albi, Sara Bicego, Michael Herty, Yuyang Huang, Dante Kalise, Chiara Segala
- **Copyright**: Copyright © 2024 Giacomo Albi, Sara Bicego, Michael Herty, Yuyang Huang, Dante Kalise, Chiara Segala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15611 (`arXiv:2402.15611`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations and proofs compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Section 2 (Optimal control for collective dynamics)**: Second-order Cucker-Smale consensus dynamics, conservation of ensemble mean velocity, consensus cost functional, Pontryagin Maximum Principle (PMP) Hamiltonian and optimality system, finite- and infinite-horizon Hamilton-Jacobi-Bellman (HJB) Hamiltonian minimization, State-Dependent Riccati Equation (SDRE) reduction and value-gradient chain rule, frozen discrete algebraic Riccati step, and Cucker-Smale semilinearization.
- **Section 3 (Supervised learning MPC approach)**: Synthetic PMP and SDRE training-target generation, feedforward neural networks with layerwise activations (bridged to `NeuralNetwork.ANNChain`), empirical mean squared error (`ℒ_0`) and gradient-augmented (`ℒ_1`) regression losses with nonnegativity, zero-loss characterization, and error bounds, and forward-Euler receding-horizon closed-loop trajectories.
- **Section 4 (Moment-driven predictive control)**: Equilibrium-shifted linearized Cucker-Smale coupling matrix `P`, block Riccati reduction, dimensional reduction of the `N × N` differential Riccati equation to the coupled `(k_d, k_o)` scalar ODE system (Proposition 1) and open-loop feedback law, mean-field velocity variance identities, Gronwall variance bounds (Proposition 2), and the Moment-Driven Predictive Control (MdPC) adaptive recalibration trigger algorithm with non-Zeno progression and finite-step termination (Algorithm 1).
- **Section 5 (Numerical Tests)**: Empirical simulation experiments and CPU timing comparisons (`N = 50`, `d = 2`) are outside the scope of formal proof.
- **Statement Discrepancies**: Six compiled statement discrepancies in `main_preprint.tex` (sign/coefficient typos in Eqs. (5), (10), (14), semilinearization indexing/entries in Eqs. (25)–(29), mean-field ansatz scaling in Proposition 1, and lower-bound damping factor in Proposition 2) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2402_15611.lean`](Papers/arxiv_2402_15611/): Root umbrella importing all modules of `Papers.arxiv_2402_15611`.
- [`OptimalControlCollective.lean`](Papers/arxiv_2402_15611/OptimalControlCollective.lean): Section 2 Cucker-Smale dynamics, PMP, HJB, and SDRE formalization.
- [`SupervisedLearningMPC.lean`](Papers/arxiv_2402_15611/SupervisedLearningMPC.lean): Section 3 gradient-augmented supervised learning and receding-horizon trajectory formalization.
- [`MomentDrivenRiccati.lean`](Papers/arxiv_2402_15611/MomentDrivenRiccati.lean): Section 4.1 linearized Cucker-Smale matrix and Riccati dimensional reduction (Proposition 1).
- [`MomentDrivenMPC.lean`](Papers/arxiv_2402_15611/MomentDrivenMPC.lean): Sections 4.2–4.3 mean-field variance bounds (Proposition 2) and MdPC adaptive trigger algorithm (Algorithm 1).
