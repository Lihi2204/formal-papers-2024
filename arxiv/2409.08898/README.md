# Kraus is King: High-order Completely Positive and Trace Preserving (CPTP) Low Rank Method for the Lindblad Master Equation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Daniel Appelö and Yingda Cheng, *Kraus is King: High-order Completely Positive and Trace Preserving (CPTP) Low Rank Method for the Lindblad Master Equation*, `arXiv:2409.08898` (`main.tex` and `numerical_examples.tex`, submitted 2025-04-30).

None.

## Source & Attribution

- **Title**: *Kraus is King: High-order Completely Positive and Trace Preserving (CPTP) Low Rank Method for the Lindblad Master Equation*
- **Author(s)**: Daniel Appelo, Yingda Cheng
- **Copyright**: Copyright © 2025 Daniel Appelo, Yingda Cheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.08898 (`arXiv:2409.08898v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, propositions, theorems, and quantum-system constructions in the compiled source (`main.tex` and `numerical_examples.tex`, `arXiv:2409.08898`, submitted 2025-04-30), verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lindblad Master Equation, Kraus Form, and Integrating Factor Rewrite (`Papers/arxiv_2409_08898/LindbladIF.lean`)**:
   - Finite Kraus superoperators $\mathcal{G}_K(\rho) = \sum_l K_l \rho K_l^\dagger$, complete positivity (`Matrix.IsCompletelyPositive`), trace preservation (`Matrix.IsTracePreserving`), and trace renormalization (`traceNormalize`) yielding valid unit-trace density matrices (`Matrix.IsDensityMatrix`).
   - Effective non-Hermitian Hamiltonian $H_{\mathrm{eff}} = H + \frac{1}{2\mathrm{i}} L^\dagger L$ (and multi-channel $H_{\mathrm{eff}} = H + \frac{1}{2\mathrm{i}} \sum_\alpha \gamma_\alpha L_\alpha^\dagger L_\alpha$), effective generator $J = -\mathrm{i} H_{\mathrm{eff}}$, and the splitting $\mathcal{L}(\rho) = \mathcal{L}_J(\rho) + \mathcal{L}_L(\rho)$.
   - Exact exponential flow $U(\tau) = \exp(\tau J)$, $k$-th order Taylor flow $\hat{U}_k(\tau) = \sum_{m=0}^k \frac{\tau^m}{m!} J^m$, recursive derivative $\frac{\mathrm{d}}{\mathrm{d}\tau}\hat{U}_{k+1}(\tau) = J\hat{U}_k(\tau)$, Cholesky factor ODE equivalence $\frac{\mathrm{d}}{\mathrm{d}t}V = JV \implies \frac{\mathrm{d}}{\mathrm{d}t}(VV^\dagger) = J(VV^\dagger) + (VV^\dagger)J^\dagger$, and the integrating factor ODE identity $\frac{\mathrm{d}}{\mathrm{d}t}(U(-t)\rho(t)U(-t)^\dagger) = U(-t)\mathcal{L}_L(\rho(t))U(-t)^\dagger$.

2. **Integrating Factor Runge–Kutta Scheme and Complete Positivity (`Papers/arxiv_2409_08898/IFScheme.lean`)**:
   - Explicit $s$-stage Butcher tableaux (`ButcherTableau`) with non-negativity (`a_{ij} \ge 0`, `b_i \ge 0`) and consistency conditions, instantiated on both the classic 4-stage RK4 tableau (`rk4Tableau`) and the 3-stage Shu–Osher strong-stability-preserving tableau (`shuOsherRK3Tableau`).
   - Full-rank integrating factor Runge–Kutta update (`ifRKStage`, `ifRKStep`, `ifRKSuperop`, `ifRKCPTPStep`), equivalence with the explicit Runge–Kutta discretization of the integrating-factor differential equation when $U(\tau) = \exp(\tau J)$, and complete positivity of `ifRKSuperop` for any flow propagator $U$ (exact exponential or Taylor polynomial) whenever $\Delta t \ge 0$ and the tableau has non-negative entries.

3. **Truncated SVD Kraus Representation (`Papers/arxiv_2409_08898/TruncatedSVDCP.lean`)**:
   - Spectral / singular value truncation $\mathcal{T}_{\epsilon, r_{\max}}[A] = U D \Lambda D^\dagger U^\dagger$ at rank $r = \min(r_\epsilon, r_{\max})$ for positive semidefinite Hermitian matrices $A = U \Lambda U^\dagger$.
   - Proof of Theorem 1: $\mathcal{T}_{\epsilon, r_{\max}}[A] = (U D U^\dagger) A (U D U^\dagger)^\dagger$, exhibiting $\mathcal{T}_{\epsilon, r_{\max}}[A]$ in Kraus form with completely positive conjugation map $X \mapsto (U D U^\dagger) X (U D U^\dagger)^\dagger$, together with positive semidefiniteness, rank bound $\le r \le r_{\max}$, trace contraction, exact Frobenius tail error $\|A - \mathcal{T}_{\epsilon, r_{\max}}[A]\|_F^2 = \sum_{j \ge r} \sigma_j^2$, exact recovery at $\epsilon = 0, r_{\max} \ge N$, and low-rank Cholesky factor reconstruction $\hat{W}\hat{W}^\dagger = \mathcal{T}_{\epsilon, r_{\max}}[W W^\dagger]$.

4. **CPTP Low-Rank Integrating Factor Scheme (`Papers/arxiv_2409_08898/LowRankIF.lean`)**:
   - Factor-space low-rank integrating factor Runge–Kutta evolution (`lowRankIFStageFactor`, `lowRankIFStepFactor`, `lowRankIFStepMat`, `lowRankIFCPTPStep`), proving positive semidefiniteness, rank preservation ($\mathrm{rank} \le r_{\max}$), Kraus/CP composition structure, density-matrix preservation after trace normalization, exact coincidence with the full-rank IF scheme when $\epsilon = 0$ and $r_{\max} \ge N$, and CPTP preservation under the alternative jump-term pre-truncation variant.

5. **Numerical Example Models (`Papers/arxiv_2409_08898/Examples.lean`)**:
   - Harmonic oscillator lowering operator $a_{l,l+1} = \sqrt{l}$ with number-operator identity $a^\dagger a = \mathrm{diag}(0, 1, \ldots, m-1)$, the Riesch–Jirauschek two-channel decoherence model ($L_1 = \frac{1}{\sqrt{2}}10^5 a$, $L_2 = 10^5 a^\dagger a$), and a concrete $2 \times 2$ amplitude-damping witness showing that explicit forward Euler loses positive semidefiniteness for $\Delta t > 1$ whereas IF-RK4 preserves complete positivity for all $\Delta t \ge 0$.
   - Composite qubit–cavity Jaynes–Cummings Hamiltonian $H = \lambda(b\sigma^+ + b^\dagger\sigma^-)$ (proved Hermitian), cavity dissipation $L = \sqrt{\kappa} b$, coherent initial state $V = \binom{0}{1} \otimes \frac{\mathbf{v}}{\|\mathbf{v}\|}$ (proved unit-trace, rank-1 density matrix), revival time $t_r = 2\pi |v| / \lambda$, and complete positivity of IF-RK4 with exact and 4th-order Taylor flows.

*(Empirical trajectory plots and convergence tables in `numerical_examples.tex` are simulation outputs outside formal theorem scope.)*

## Module Map

- [`Papers/arxiv_2409_08898.lean`](Papers/arxiv_2409_08898/) — Root umbrella importing all paper modules.
- [`Papers/arxiv_2409_08898/LindbladIF.lean`](Papers/arxiv_2409_08898/LindbladIF.lean) — Kraus superoperators, trace normalization, effective Hamiltonian $H_{\mathrm{eff}}$, exact/Taylor flows, and integrating factor ODE.
- [`Papers/arxiv_2409_08898/IFScheme.lean`](Papers/arxiv_2409_08898/IFScheme.lean) — Explicit Butcher tableaux, full-rank IF-RK scheme, complete positivity theorem, and classic RK4 instantiation.
- [`Papers/arxiv_2409_08898/TruncatedSVDCP.lean`](Papers/arxiv_2409_08898/TruncatedSVDCP.lean) — Truncated SVD Kraus representation (`Theorem 1`), Frobenius tail error, and low-rank Cholesky factors.
- [`Papers/arxiv_2409_08898/LowRankIF.lean`](Papers/arxiv_2409_08898/LowRankIF.lean) — CPTP low-rank IF scheme, $\epsilon = 0$ exact consistency, and alternative jump pre-truncation.
- [`Papers/arxiv_2409_08898/Examples.lean`](Papers/arxiv_2409_08898/Examples.lean) — Riesch–Jirauschek decoherence model, explicit Euler positivity counterexample, and Jaynes–Cummings cavity QED model.
