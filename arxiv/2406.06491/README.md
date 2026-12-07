# Formalization of `arXiv:2406.06491v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Jordan Culp and Wilten Nicola, *Input Driven Synchronization of Chaotic Neural Networks with Analyticaly Determined Conditional Lyapunov Exponents* (`arXiv:2406.06491v1`).

## Formalization Notes

The notes below record verified mathematical statement discrepancies identified during formalization of `manuscript.tex` (`arXiv:2406.06491v1`, Jordan Culp and Wilten Nicola, *Input Driven Synchronization of Chaotic Neural Networks with Analyticaly Determined Conditional Lyapunov Exponents*), together with compiling Lean 4 counterexamples and amended theorems.

### 1. Missing $\pi\nu$ factor in the sinusoidal steady state (`manuscript.tex`, line 79)

- **Source text (`arXiv:2406.06491v1`, line 79)**: For $c(t) = \cos(2\pi\nu t)$ with $\nu = 0.05$, the manuscript states that the synchronous solution approaches
  $$\frac{2\sin(2\pi\nu t) + \cos(2\pi\nu t)}{4\pi^2\nu^2 + 1}.$$
- **Note**: Differentiating $\sin(2\pi\nu t)$ in the steady-state ansatz for $\dot{x}_s + x_s = \cos(2\pi\nu t)$ produces $2\pi\nu$, not $2$. The exact asymptotic steady state is
  $$\frac{2\pi\nu\sin(2\pi\nu t) + \cos(2\pi\nu t)}{4\pi^2\nu^2 + 1}.$$
- **Lean counterexample & repair** (`Papers/arxiv_2406_06491/SynchronousSolution.lean`):
  - `not_tendsto_syncSol_cos_sub_unscaledSteadyState` proves at $\nu = 1/20$ and $x_0 = 0$ that `syncSol (fun s ↦ Real.cos (2 * Real.pi * (1 / 20) * s)) 0 t` does not converge to the unscaled formula as $t \to \infty$.
  - `syncSol_cos_eq` and `tendsto_syncSol_cos_sub_steadyState` establish the closed-form solution and decay to the repaired steady state for all $\nu, x_0 \in \mathbb{R}$.

### 2. Non-existence of the Cesàro limit $q$ under bounded derivative alone (`manuscript.tex`, lines 96–98)

- **Source text (`arXiv:2406.06491v1`, lines 85–98)**: For an arbitrary $c \in C[0, \infty)$, lines 96–98 state that $0 \le \phi'(x) \le M$ implies the existence of
  $$q = \lim_{T \to \infty} \frac{1}{T}\int_0^T \phi'(x_s(s))\,ds$$
  via the squeeze theorem.
- **Note**: The derivative bound $0 \le \phi'(x) \le M$ squeezes every finite-horizon average $q^*(T) = \frac{1}{T}\int_0^T \phi'(x_s(s))\,ds$ into $[0, M]$, which guarantees boundedness rather than convergence. For continuous $c \in C[0, \infty)$ and smooth sigmoidal $\phi = \tanh$ ($0 \le \tanh'(x) \le 1$), $q^*(T)$ can oscillate without limit.
- **Lean counterexample & repair** (`Papers/arxiv_2406_06491/SynchronousSolution.lean` & `MasterStability.lean`):
  - `exists_contOn_input_tanh_not_exists_hasTimeAvgDeriv` constructs a continuous input $c : \mathbb{R} \to \mathbb{R}$ and $\phi = \tanh$ yielding $x_s(t) = \mathrm{artanh}(\frac{1}{2}\cos(\log(t+1)))$ for $t \ge 0$, whose finite-horizon average evaluates to $17/20$ along $a_n = e^{(n+1)\pi} - 1$ and $\ge 9/10$ along $b_n = e^{\pi/2 + n\pi} - 1$, giving a counterexample to convergence.
  - `timeAvgDeriv_mem_Icc_of_deriv_mem_Icc` and `mem_Icc_of_hasTimeAvgDeriv` capture the true squeeze containment in $[0, M]$; `hasTimeAvgDeriv_of_periodic`, `hasTimeAvgDeriv_syncSol_zero_input`, and `hasTimeAvgDeriv_of_tendsto` prove convergence of $q$ under periodicity or asymptotic convergence of $\phi' \circ x_s$.

### 3. Longitudinal conditional Lyapunov exponent is $-1$, not $0$ (`manuscript.tex`, line 180)

- **Source text (`arXiv:2406.06491v1`, line 180)**: For a row-balanced weight matrix $\omega$, line 180 states the conditional Lyapunov spectrum as
  $$l_0 = 0, \qquad l_i = -1 + \mu_i q, \quad i = 1, \dots, N-1.$$
- **Note**: While exact row-balance $\sum_{j=1}^N \omega_{ij} = 0$ ensures that $\mathbf{1} = (1, \dots, 1)^\top$ is an eigenvector of $\omega$ with eigenvalue $\lambda_0 = 0$, the driven RNN equation $\dot{x} = -x + \omega\phi(x) + c(t)\mathbf{1}$ retains the leak $-x_i$. Hence the longitudinal perturbation mode $\epsilon(t) = \eta_0(t)\mathbf{1}$ satisfies $\dot{\eta}_0 = -\eta_0$, giving conditional Lyapunov exponent $l_0 = -1 + 0 \cdot q = -1$, not $0$.
- **Lean counterexample & repair** (`Papers/arxiv_2406_06491/MasterStability.lean`):
  - `rowBalanced_two_condLyapunovExp_ne_zero` exhibits the $N = 2$ symmetric row-balanced diagonalizable matrix $\omega = \begin{pmatrix} -1 & 1 \\ 1 & -1 \end{pmatrix}$ with $\phi = \tanh$, $c = 0$, and $x_s = 0$ ($q = 1$), whose conditional Lyapunov exponents are $\{-1, -3\}$, so $0$ does not appear in the spectrum.
  - `IsRowBalanced.hasEigenvalue_zero` and `hasDerivAt_variationalMatrix_syncVec_iff` prove for every $N \neq 0$ and row-balanced $\omega$ that $\lambda_0 = 0$ yields the pure-leak equation $\dot{\eta}_0 = -\eta_0$ and `condLyapunovExp 0 q = -1`.

### 4. Summand index $\epsilon_i$ vs. $\epsilon_j$ in the non-row-balanced variational equation (`manuscript.tex`, line 200)

- **Source text (`arXiv:2406.06491v1`, line 200)**: For a non-row-balanced network driven by neuron-specific forcing $c_i(t) = \dot{x}_s(t) + x_s(t) - \Omega_i \phi(x_s(t))$, line 200 writes
  $$\dot{\epsilon}_i(t) = -\epsilon_i + \sum_{j=1}^N \omega_{ij}\phi'(x_s)\epsilon_i.$$
- **Note**: Differentiating $\sum_{j=1}^N \omega_{ij}\phi(x_s(t) + \epsilon_j(t))$ with respect to $\epsilon$ produces $\sum_{j=1}^N \omega_{ij}\phi'(x_s(t))\epsilon_j(t)$ (factor $\epsilon_j$, matching $-I_N + \phi'(x_s(t))\omega$). Substituting $\epsilon_i$ replaces the matrix action by diagonal multiplication by the row sum $\Omega_i$.
- **Lean counterexample & repair** (`Papers/arxiv_2406_06491/NonRowBalanced.lean`):
  - `exists_nonRowBalanced_fderiv_ne_rowSumDiag` exhibits the non-row-balanced diagonalizable $2 \times 2$ matrix $\omega = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ at $x_s = 0$, $\phi = \tanh$, and $\epsilon = (1, -1)^\top$, where the true variational derivative component is $-2$ while the $\epsilon_i$-summand expression evaluates to $0$.
  - `hasFDerivAt_rnnGeneralField_syncVec` and `hasDerivAt_perturbation_rnnGeneralField_iff` prove that the exact Fréchet derivative of `rnnGeneralField` at `syncVec N (x_s t)` is `variationalMatrix ω φ x_s t` (identical to the row-balanced case).

### 5. Stability threshold $q^{-1}$ vs. $q$ (`manuscript.tex`, lines 210–212)

- **Source text (`arXiv:2406.06491v1`, lines 208–212)**: Line 210 writes
  $$\mu_i \le q^{-1} = \lim_{T \to \infty}\frac{1}{T}\int_0^T \phi'(x_s(s))\,ds',$$
  and line 212 states: "Thus, all real-components of the eigenvalues of $\bm\omega$ must lie to the left of $q$."
- **Note**: Line 210 equates $q^{-1}$ with the integral defining $q$, and line 212 writes $q$ instead of $q^{-1}$ (for $q > 0$). Solving $l_i = -1 + \mu_i q < 0$ for $q > 0$ yields $\mu_i < q^{-1}$, as used elsewhere in Subsections 2.3–2.4 and Figures 2–3.
- **Lean counterexample & repair** (`Papers/arxiv_2406_06491/NonRowBalanced.lean`):
  - `condLyapunovExp_threshold_discrepancy` verifies at $q = 41/50$ (from Subsection 2.4 with $A = 0.6$) and $\mu = 1$ that $q^{-1} = 50/41 \neq q$ and `condLyapunovExp 1 (41 / 50) = -9 / 50 < 0` even though $1 \le 41/50$ fails (and when $q = 0$, `condLyapunovExp_zero_right` gives $l = -1 < 0$ for all $\mu \in \mathbb{R}$, without $q^{-1}$ being needed).
  - `condLyapunovExp_nonpos_iff_le_inv`, `condLyapunovExp_neg_iff_lt_inv`, and `forall_hasEigenvalue_condLyapunovExp_neg_iff` establish the sharp reciprocal characterization $\mu_i < q^{-1}$ for $q > 0$.

## Source & Attribution

- **Title**: *Input Driven Synchronization of Chaotic Neural Networks with Analyticaly Determined Conditional Lyapunov Exponents*
- **Author(s)**: Jordan Culp, Wilten Nicola
- **Copyright**: Copyright © 2024 Jordan Culp, Wilten Nicola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06491 (`arXiv:2406.06491v1`); arXiv nlin.CD (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical results in Section 2 of `manuscript.tex` (`arXiv:2406.06491v1`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Row-balanced networks & synchronous trajectories**: Exact row-sum balance $\sum_{j=1}^N \omega_{ij} = 0$, empirical row-centering $\omega_{ij} = J_{ij} - \frac{1}{N}\sum_{k=1}^N J_{ik}$ and its expectation/second-moment identities, reduction of the common-input RNN to $\dot{x}_s = -x_s + c(t)$, variation-of-constants existence and uniqueness on $[0, \infty)$ and $\mathbb{R}$, zero-input exponential decay, cosine steady-state asymptotics, and finite-horizon squeeze bounds for $\frac{1}{T}\int_0^T \phi'(x_s(s))\,ds$.
- **Master stability function & conditional Lyapunov spectrum**: Exact nonlinear perturbation equation and Fréchet derivative $-I_N + \phi'(x_s(t))\omega$, complex diagonalization decoupling into $N$ scalar MSF modes, global solutions for real and complex scalar modes and $2 \times 2$ conjugate-pair blocks, the conditional Lyapunov spectrum $l_i = -1 + \mu_i q$, longitudinal eigenvector analysis, and periodic Cesàro averaging $q = \nu\int_0^{\nu^{-1}}\phi'(x_s(s))\,ds$.
- **Non-row-balanced forcing, thresholds, and nonlinear local stability**: Neuron-specific forcing $c_i(t) = \dot{x}_s(t) + x_s(t) - \Omega_i \phi(x_s(t))$, characterization of neuron-independence, equivalence of the perturbation linearization with the row-balanced operator, reciprocal stability equivalence $\mu_i < q^{-1}$ ($q > 0$), supercritical amplitude divergence for $\mu_i > q^{-1}$, and a nonlinear Floquet–Lyapunov local exponential stability theorem for periodic synchronous solutions of $C^2$ RNNs.
- **Benchmark signals & exactly solvable $\tanh$/$\mathrm{artanh}$ case**: Forcing recovery for the oscillator-sum and time-rescaled Lorenz trajectories, exact reduction of the MSF blocks for $\phi = \tanh$ and $x_s(t) = \mathrm{artanh}(A\cos(2\pi f t))$ ($|A| < 1$, $f \neq 0$), exact closed-form exponent integral, frequency-independent average $q = 1 - A^2/2$ and stability threshold $\mu_i < (1 - A^2/2)^{-1}$, nonlinear local exponential stability, exact $A = 0.6$ threshold $50/41$, and an explicit $N = 3$ non-symmetric row-balanced complex-eigenvalue transition witness.

**Non-theorem scope boundary**: Empirical Monte Carlo / numerical ODE simulations in Figures 1–3 ($N = 1000$ random matrix ensembles, finite-step integration of the Lorenz ODE and $q(t)$ up to $t = 5000$, and simulated neuron trajectories) are numerical experiments rather than mathematical proofs; the formalization verifies the exact analytical formulas, Lorenz/oscillator forcing identities, rational reciprocal checks, and a finite-dimensional $N = 3$ transition witness.

Five statement discrepancies in `arXiv:2406.06491v1` are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2406_06491.lean`](Papers/arxiv_2406_06491/): Root umbrella re-exporting all submodules.
- [`Defs.lean`](Papers/arxiv_2406_06491/Defs.lean): Row sums, row-centering and moment identities, RNN vector fields, synchronous trajectory `syncSol`, variational matrix, $2 \times 2$ MSF block matrix, perturbation amplitude, Cesàro slope averages, conditional Lyapunov exponents, and complex diagonalizability.
- [`SynchronousSolution.lean`](Papers/arxiv_2406_06491/SynchronousSolution.lean): Common-input synchronous reduction, variation-of-constants existence/uniqueness, zero-input decay, sinusoidal asymptotics and line 79 witness, squeeze bounds and line 96–98 counterexample.
- [`MasterStability.lean`](Papers/arxiv_2406_06491/MasterStability.lean): Fréchet linearization, complex eigenmode decoupling, scalar and $2 \times 2$ conjugate-pair MSF block solutions, conditional Lyapunov spectrum and line 180 counterexample, and periodic Cesàro time-averaging.
- [`NonRowBalanced.lean`](Papers/arxiv_2406_06491/NonRowBalanced.lean): Non-row-balanced neuron-specific forcing, perturbation linearization and line 200 witness, reciprocal threshold equivalences and line 210–212 witness, supercritical amplitude divergence, and nonlinear Floquet–Lyapunov local exponential stability.
- [`ExactlySolvable.lean`](Papers/arxiv_2406_06491/ExactlySolvable.lean): Oscillator-sum and Lorenz forcing recovery, $\phi = \tanh$ MSF reduction for $x_s(t) = \mathrm{artanh}(A\cos(2\pi f t))$, exact exponent integral, frequency-independent local exponential stability, $A = 0.6$ threshold $50/41$, and the $N = 3$ circulant witness.
- `## Formalization Notes`: Verified mathematical discrepancies in `arXiv:2406.06491v1` with counterexamples and repairs.
