# Dynamics Around the Earth–Moon Triangular Points in the Hill Restricted 4-Body Problem

Lean 4 formalization of the analytical mathematical framework from `arXiv:2402.18081`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on two minor indexing discrepancies in Section 3.1 of the compiled source (`main.tex`, `arXiv:2402.18081`):

1. **Fourier mode range in the homological differential equation (`\label{eqn:SolveDE}`, line 326, and line 332)**:
   - **Source statement**: In Eq. `\label{eqn:SolveDE}` (line 326), the generating-function Fourier expansion is written with `j \ge 0`, and line 332 specifies `h_{n,j}^k = 0` for `j > 0` (`j \notin J_k`) to eliminate time dependence from a trigonometric series `a_n^k(\tau) = \sum_j a_{n,j}^k e^{j \mathrm{i}\tau}`.
   - **Note**: For general periodic coefficients `a_n^k(\tau)` containing negative Fourier modes `j < 0` (such as real cosine or sine harmonics `e^{\pm 2\mathrm{i}\tau}`), restricting the sum to `j \ge 0` omits negative-index terms and fails to solve `\omega_S \frac{d g_n^k}{d\tau} - \langle \bar{\omega}, k^2 - k^1 \rangle g_n^k = a_n^k - h_n^k`.
   - **Formalization**: `cmHomologicalFourier_nonneg_mode_counterexample` (`Papers/arxiv_2402_18081/CenterManifold.lean`) exhibits `a(\tau) = e^{-2\mathrm{i}\tau}` where the `j \ge 0` truncation produces `g = 0` and fails to satisfy the differential equation at `\tau = 0`, while summing over all `j \in \mathbb{Z}` (`cmHomologicalFourier_hasDerivAt` and `cmHomologicalFourier_nonresonant_time_elim`) solves the equation identically for all `\tau \in \mathbb{R}`.

2. **Resonance module `J_k` for off-diagonal multi-indices (Section 3.1, line 328)**:
   - **Source statement**: Line 328 defines `J_k = \{ j \in \mathbb{Z} \mid j\mathrm{i}\omega_S - \langle \bar{\omega}, k^2 - k^1 \rangle = 0 \}` and states that in the Sun–Earth–Moon HR4BP, `J_k` contains only zero for each `k`.
   - **Note**: Under the nonresonance hypothesis on `(\omega_S, \omega_2, \omega_3)` with `\omega_1 \ne 0`, `0 \in J_k` holds if and only if `k^1 = k^2` (`J_k = \{0\}`), whereas for every off-diagonal multi-index `k^1 \ne k^2`, `0 \notin J_k` and `J_k = \emptyset`.
   - **Formalization**: `cmResonanceModule_nonzero_mode_counterexample` (`Papers/arxiv_2402_18081/CenterManifold.lean`) verifies `0 \notin J_k` and `J_k = \emptyset` when `k^1 = (1, 0, 0) \ne (0, 0, 0) = k^2` and `\omega_1 = 1 \ne 0`, and `cmResonanceModule_eq_of_nonresonant` characterizes `j \in J_k \iff j = 0 \wedge k^1 = k^2`.

## Source & Attribution

- **Title**: *Dynamics Around the Earth-Moon Triangular Points in the Hill Restricted 4-Body Problem*
- **Author(s)**: Luke T. Peterson, Gavin Brown, Àngel Jorba, Daniel Scheeres
- **Copyright**: Copyright © 2024 Luke T. Peterson, Gavin Brown, Àngel Jorba, Daniel Scheeres (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.18081 (`arXiv:2402.18081`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live inside `namespace Papers.arxiv_2402_18081` and are proved under standard Lean axioms:

- **HR4BP Model, Symmetries, and Triangular Equilibria** (`Papers/arxiv_2402_18081/HR4BP.lean`, Sections 2.1, 3.2, and 4.3):
  - Hill variational orbit Fourier series $\bar{\xi}(\tau)$ and $\bar{\eta}(\tau)$, $\pi$-periodicity, and parity symmetries.
  - HR4BP effective potential $V(x, y, z, \tau; \mu, m)$ and Hamiltonian $H(x, y, z, p_x, p_y, p_z, \tau; \mu, m)$, Legendre transform between velocities and conjugate momenta, and equivalence between Hamilton's equations and the Newtonian equations of motion.
  - $\pi$-periodicity in $\tau$ ($\omega_S = 2$), discrete symmetries $S_y$ (coupled with $\tau \mapsto -\tau$) and $S_z$, and invariance of the planar subsystem $\{z = 0, p_z = 0\}$.
  - CR3BP limit ($m \to 0$, $m^2 / a_0(m)^3 \to 1$, $\bar{\xi}, \bar{\eta} \to 0$) and equilibrium proof for the triangular points $L_{4,5} = (1/2 - \mu, \pm\sqrt{3}/2, 0)$.
  - Discrete Fourier rotation operator $R_{-\rho}$ on a $(2N + 1)$-node angle grid and single-impulsive lunar departure $\Delta V$ magnitude bounds.
- **Subharmonic Melnikov Theory, Symplectic Monodromy, and BCP Comparison** (`Papers/arxiv_2402_18081/Melnikov.lean`, Sections 2.2 and 5.1):
  - Second-order HR4BP perturbation tensors $\mathbf{g}_2$, $\mathbf{h}_2$, and $[P]$, subharmonic Melnikov integral $\mathcal{M}(s, \tau_0)$, $\pi$-periodicity in $\tau_0$, phase-shift covariance, $\pi$-symmetry and $\pi/2$-antiperiodicity along $2\pi$-periodic orbits, reduction of the $\mathbf{g}_2$ work integral, closed-form benchmark evaluation, and Hamiltonian and rotating-frame energy principles.
  - Symplecticity of the coordinate monodromy matrix of jointly $C^2$ time-dependent Hamiltonian flows, Krein reciprocal and conjugate eigenvalue quartets, Fredholm continuation and period-doubling criterion, and the exhaustive elliptic / hyperbolic / parabolic spectral trichotomy for $2 \times 2$ real symplectic blocks.
  - Bicircular restricted 4-body problem (BCP) Hamiltonian $H_{\mathrm{BCP}}$ and $\varepsilon$-continuation family $H_{\mathrm{BCP}}^\varepsilon$, barycentric solar tidal cancellation, $180^\circ$ planar primary-convention equivalence with the CR3BP, and comparison of the $(2\pi / \omega_S)$ BCP period with the $\pi$ HR4BP period.
- **Center Manifold Reduction** (`Papers/arxiv_2402_18081/CenterManifold.lean`, Section 3.1):
  - Autonomized Hamiltonian $H(q, p, \tau, I_S) = \omega_S I_S + \mathcal{H}^{\mathrm{EM}}(\tau, q, p)$ on extended phase space, symplectic complexification/realification transformations and matrices, formal Poisson algebra on `MvPolynomial (Fin 3 ⊕ Fin 3) ℂ` (antisymmetry, Leibniz, Jacobi), eigenmonomial identity for the quadratic normal form, resonance module characterization, homological Fourier ODE solver, saddle integral invariance ($I_1 = q_1 p_1$), formal Lie derivatives, and center manifold invariance and energy conservation.
- **Invariant Tori, Normal Stability, and Hyperbolic Manifolds** (`Papers/arxiv_2402_18081/InvariantTori.lean`, Sections 3.2–3.4, 4.2.3, and 4.2.5):
  - $T$-periodic two-time cocycles, quasi-periodic 2-tori and stroboscopic invariant curves $\varphi_T(u(\theta_1)) = u(\theta_1 + \rho)$, phase-shift invariance, and 2:1 two-step iterate symmetry.
  - Generalized eigenvalue problem $A(\theta)\psi(\theta) = \lambda R_\rho \psi(\theta)$, spectral circle symmetry $\lambda \mapsto e^{-\mathrm{i} k \rho}\lambda$, Fourier coefficients and tail truncation error $TE(\psi, N)$, and unity tangent eigenpairs along an invariant curve and along a one-parameter family.
  - First-order derivative and $o(h)$ linearization error on the fundamental cylinder $u(\theta_1) + h\psi_{s,u}(\theta_1)$, unique multiplicative fundamental-domain partitions $[h_0, \lambda_u h_0)$ and $[h_0, h_0 / \lambda_s)$, and the planar codimension dimension count $\dim(W_{cs} \cap W_{cu}) = 1$ in a 5-dimensional extended phase space.

**Computational scope boundary**: The numerical continuation computations, discrete Fourier–Newton invariant-torus families (`DE L4 H`, `DE L4 V`, `L4 2:1 H1`, `L4 2:1 H2`, `L4 2:1 V`), numerical eigenvalue plots, and $251 \times 251$ cylinder-set trajectory propagations in Sections 4.1–4.3 are numerical experiments and are not reproduced numerically in Lean.

## Module Overview

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2402_18081.lean` | All | Root umbrella re-exporting all formalization modules |
| `Papers/arxiv_2402_18081/HR4BP.lean` | §2.1, §3.2, §4.3 | Hill variational orbit, HR4BP Hamiltonian and potential, Hamilton–Newton equivalence, $\pi$-periodicity, $S_y$ and $S_z$ symmetries, CR3BP limit, $L_{4,5}$ equilibria, discrete Fourier rotation, impulsive $\Delta V$ |
| `Papers/arxiv_2402_18081/Melnikov.lean` | §2.2, §5.1 | $O(m^2)$ Melnikov integral $\mathcal{M}(s, \tau_0)$, energy principles, symplectic monodromy and Krein quartets, $2 \times 2$ spectral trichotomy, BCP Hamiltonian and CR3BP equivalence |
| `Papers/arxiv_2402_18081/CenterManifold.lean` | §3.1 | Autonomized Hamiltonian, symplectic complexification, formal Poisson algebra, homological Fourier solver, saddle integral, center manifold invariance |
| `Papers/arxiv_2402_18081/InvariantTori.lean` | §3.2–§3.4, §4.2.3, §4.2.5 | Quasi-periodic 2-tori, stroboscopic invariant curves, generalized eigenvalue problem, truncation error, fundamental cylinder, 2:1 symmetry, planar codimension count |
