# Formalization of *Charged Particle in Lie-Poisson Electrodynamics* (`arXiv:2412.10247v1`)

## Formalization Notes

The following discrepancies were identified while formalizing the compiled source (`MQ_01d++.tex`, `arXiv:2412.10247v1`). Each entry records the exact source location, a compiling counterexample in Lean 4, and the amended statement proved in the formalization.

1. **Sign in the coordinate-transformation PDE (Section 2d, Eq. (2.35), line 839 of `MQ_01d++.tex`)**
   - **Printed statement**:
     $$\mathcal{C}^{\alpha\beta}_\nu\,\Delta^\mu_\alpha(p) + \gamma^\beta_\alpha(p)\,\partial^\alpha_p \Delta^\mu_\nu(p) = 0.$$
   - **Note**: For $\Delta^\mu_\nu(p) = \bar{\rho}^\mu_\alpha(p)\bar{\gamma}^\alpha_\nu(p)$ (Eq. (2.36), line 843) to satisfy this PDE and yield $\delta_f \xi^\mu(x, A(x)) = 0$ (Eq. (2.33), line 830) under $\delta_f x^\nu = -\mathcal{C}^{\nu\alpha}_\beta x^\beta \partial_\alpha f$, the first term requires a minus sign:
     $$-\mathcal{C}^{\alpha\beta}_\nu\,\Delta^\mu_\alpha(p) + \gamma^\beta_\alpha(p)\,\partial^\alpha_p \Delta^\mu_\nu(p) = 0.$$
     In the 4D $\kappa$-Minkowski specialization at $p = 0$, $\beta = 0$, $\mu = 1$, $\nu = 1$, the printed plus-sign left-hand side evaluates to $-2\kappa \neq 0$ for all $\kappa \neq 0$.
   - **Formalization**:
     - Counterexample: `Papers.arxiv_2412_10247.kappa_eq235_sign_counterexample` (`Papers/arxiv_2412_10247/KappaMinkowski.lean`).
     - Amended statement: `Papers.arxiv_2412_10247.SatisfiesCoordGaugePDE` and `Papers.arxiv_2412_10247.coordTransformOfInv_satisfiesCoordGaugePDE` (`Papers/arxiv_2412_10247/GaugeInvariantCoordinates.lean`), and `Papers.arxiv_2412_10247.kappaDelta_repaired_pde` (`Papers/arxiv_2412_10247/KappaMinkowski.lean`).

2. **Cross-product orientation in $\mathfrak{su}(2)$ momentum $\tilde{\boldsymbol{\pi}}(\mathbf{k}, \mathbf{A})$ (Section 3b, Eq. (3.23), line 980 of `MQ_01d++.tex`)**
   - **Printed statement**:
     $$\tilde{\boldsymbol{\pi}}(\mathbf{k}, \mathbf{A}) = \sqrt{1 - \alpha^2 |\mathbf{A}|^2}\,\mathbf{k} - \sqrt{1 - \alpha^2 |\mathbf{k}|^2}\,\mathbf{A} + \alpha\,\mathbf{k}\times\mathbf{A}.$$
   - **Note**: With the structure constants $\{x^k, x^l\} = 2\alpha\varepsilon^{klm} x^m$ (Eq. (3.12), line 944), the change of variables $\mathbf{k} = \frac{\sin\sqrt{\alpha^2|\mathbf{p}|^2}}{\sqrt{\alpha^2|\mathbf{p}|^2}}\mathbf{p}$ (Eq. (3.21), line 972), and $\bar{\boldsymbol{\pi}}$ in Eq. (3.16) (line 963) / Appendix A Eq. (A.10) (line 1255) carrying $+\alpha\,\mathbf{A}\times\mathbf{p}$, satisfying the gauge-invariance PDE (Eq. (2.4)) requires $+\alpha\,\mathbf{A}\times\mathbf{k}$ (equivalently $-\alpha\,\mathbf{k}\times\mathbf{A}$) in $\tilde{\boldsymbol{\pi}}$. With $+\alpha\,\mathbf{k}\times\mathbf{A}$, the left-hand side of Eq. (2.4) at $\mathbf{A} = \mathbf{0}$, $\mathbf{k} = (r, 0, 0)$, $\nu = 3$, $\mu = 2$ equals $-2\alpha r \neq 0$ for all $\alpha \neq 0$.
   - **Formalization**:
     - Counterexample: `Papers.arxiv_2412_10247.su2_eq323_sign_counterexample` (`Papers/arxiv_2412_10247/SpatialGaugeAndSU2.lean`).
     - Amended definition and PDE proof: `Papers.arxiv_2412_10247.su2PiTilde` and `Papers.arxiv_2412_10247.su2PiTilde_gauge_pde` (`Papers/arxiv_2412_10247/SpatialGaugeAndSU2.lean`).

3. **Mass normalization in the Laplace–Runge–Lenz Casimir identity, conservation law, and Poisson bracket (Section 3c, Eqs. (3.35) and (3.38)–(3.39), lines 1100 and 1119–1124 of `MQ_01d++.tex`)**
   - **Printed statement**:
     $$\{\mathbf{R}, \mathcal{H}\} = 0, \qquad |\mathbf{R}|^2 = Q^2 m^2 + 2\,m\,|\mathbf{L}|^2\,\mathcal{H}, \qquad \{R^i, R^j\} = -2\,m\,\varepsilon^{ijk}\,\mathcal{H}\,L^k.$$
   - **Note**: With the normalization $\mathbf{R}_{(\mathbf{0})} = \mathbf{p}\times\mathbf{L}_{(\mathbf{0})} + Q\mathbf{x}/|\mathbf{x}|$ defined in Eq. (3.36) (line 1110) and $\mathcal{H} = |\mathbf{p}|^2/(2m) + Q/|\mathbf{x}|$ (Eq. (3.26), line 1039), expanding $|\mathbf{R}_{(\mathbf{0})}|^2$ yields $Q^2 + 2m|\mathbf{L}|^2\mathcal{H} - 2(m - 1)(Q/|\mathbf{x}|)|\mathbf{L}|^2$ rather than $Q^2 m^2 + 2m|\mathbf{L}|^2\mathcal{H}$, and $\{R^i, R^j\} = (-2m\mathcal{H} + 2(m-1)Q/|\mathbf{x}|)\varepsilon^{ijk} L^k$. All three printed relations hold at unit mass $m = 1$ (or for general $m$ when $\mathbf{R}_{(\mathbf{0})}$ carries a factor of $m$ on the Coulomb term $m Q \mathbf{x}/|\mathbf{x}|$).
   - **Formalization**:
     - Counterexample: `Papers.arxiv_2412_10247.lambda_eq338_mass_sq_counterexample` (`Papers/arxiv_2412_10247/LambdaMinkowskiKepler.lean`).
     - Amended statements: `Papers.arxiv_2412_10247.deformedLRLVector_poisson_comm`, `Papers.arxiv_2412_10247.deformed_R_norm_sq`, `Papers.arxiv_2412_10247.deformed_LR_poisson_algebra`, and `Papers.arxiv_2412_10247.deformed_RR_poisson_unit_mass` (`Papers/arxiv_2412_10247/LambdaMinkowskiKepler.lean`).

4. **Placement of $t$ in the transverse electric-field trajectory $x^3(t)$ (Section 3c, Eq. (3.44), line 1183 of `MQ_01d++.tex`)**
   - **Printed statement**:
     $$x^3(t) = -\frac{E\,\lambda\,p_2(0)\,t^2}{2\,m} + \frac{E\,\lambda\,x^2(0) - p_3(0)\,t}{m} + x^3(0).$$
   - **Note**: For $A_0 = E x^1$ and $\mathbf{A} = \mathbf{0}$, the $\lambda$-Minkowski Hamilton equation for $x^3$ is $\dot{x}^3 = \{\mathcal{H}, x^3\} = E\lambda x^2(t) - p_3(t)/m = E\lambda(x^2(0) - p_2(0)t/m) - p_3(0)/m$, whose integral with initial value $x^3(0)$ is
     $$x^3(t) = x^3(0) + \left(E\,\lambda\,x^2(0) - \frac{p_3(0)}{m}\right)t - \frac{E\,\lambda\,p_2(0)\,t^2}{2\,m}.$$
     The printed expression omits the factor of $t$ multiplying $E\lambda x^2(0)$ (and divides $E\lambda x^2(0)$ by $m$).
   - **Formalization**:
     - Counterexample: `Papers.arxiv_2412_10247.lambda_eq344_trajectory_counterexample` (`Papers/arxiv_2412_10247/LambdaMinkowskiTrajectories.lean`).
     - Amended definition and proof: `Papers.arxiv_2412_10247.transverseElectricFieldTrajectory` and `Papers.arxiv_2412_10247.transverseElectricFieldTrajectory_solves_eom` (`Papers/arxiv_2412_10247/LambdaMinkowskiTrajectories.lean`).

## Source & Attribution

- **Title**: *Charged Particle in Lie-Poisson Electrodynamics*
- **Author(s)**: B. S. Basilio, V. G. Kupriyanov, M. A. Kurkov
- **Copyright**: Copyright © 2024 B. S. Basilio, V. G. Kupriyanov, M. A. Kurkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.10247 (`arXiv:2412.10247v1`); arXiv hep-th (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory contains a Lean 4 formalization of B. S. Basilio, V. G. Kupriyanov, and M. A. Kurkov, *Charged Particle in Lie-Poisson Electrodynamics* (`arXiv:2412.10247v1`, compiled source `MQ_01d++.tex`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

### Mathematical Scope

- **Sections 1 and 2a–2b (`MinkowskiPoisson.lean`, `GaugeInvariantMechanics.lean`, `GaugeInvariantCoordinates.lean`)**:
  - Mostly-minus `n`-dimensional Minkowski metric $\eta_{\mu\nu} = \mathrm{diag}(+1, -1, \dots, -1)$, index raising/lowering, Lie-algebra structure constants $\mathcal{C}^{\mu\nu}_\sigma$, linear Lie-Poisson bivector $\Theta^{\mu\nu}(x) = \mathcal{C}^{\mu\nu}_\sigma x^\sigma$, and adjoint matrix $(\hat{p})^\mu_\nu = \mathcal{C}^{\sigma\mu}_\nu p_\sigma$.
  - Phase-space Lie-Poisson bracket $\{F, G\}$ defined by $(\mathcal{C}, \gamma)$, equivalence of the coordinate Jacobi identity with the first master equation for $\gamma$, commutative relativistic particle Hamiltonian $H_{\mathbf{0}}$, equations of motion, and $U(1)$ gauge invariance.
  - Maurer–Cartan equation for the inverse matrix $\bar{\gamma}$, Darboux coordinates $X^\mu = x^\nu \bar{\gamma}^\mu_\nu(p)$ and $P_\mu = p_\mu$, infinitesimal Lie-Poisson gauge transformations $(\delta_f A_\mu, \delta_f x^\mu, \delta_f p_\mu)$, closure of the Poisson gauge algebra $[\delta_f, \delta_g] x^\mu = \delta_{\{f,g\}} x^\mu$, worldline transformation law $\delta_f A_\sigma(x(\tau)) = \gamma^\nu_\sigma(A)\partial_\nu f$, gauge-invariant momenta $\pi_\mu(p, A)$, deformed Hamiltonian $H = \pi_\mu \pi^\mu - m^2$, exact gauge variation $\delta_f \mathcal{L}$ of the first-order Lagrangian, and interval-integral gauge invariance up to boundary terms.
  - Deformed field-strength tensor $\mathcal{F}_{\mu\nu}$, Poisson gauge covariance $\delta_f \mathcal{F}_{\mu\nu} = \{\mathcal{F}_{\mu\nu}, f\}$ under the first and second master equations, and worldline gauge invariance $\delta_f(\mathcal{F}_{\mu\nu}(x(\tau))) = 0$.
- **Section 2d (`GaugeInvariantCoordinates.lean`)**:
  - Universal form factor $G(s) = \frac{s}{2} + \frac{s}{2}\coth\frac{s}{2}$ and reflection identity $G(-s) = G(s) e^{-s}$.
  - Gauge-invariant particle coordinates $\xi^\mu(x, A(x)) = \Delta^\mu_\nu(A(x)) x^\nu$, proof that $\Delta = \bar{\rho}\bar{\gamma}$ solves the coordinate gauge-invariance PDE and yields $\delta_f \xi^\mu = 0$, and the universal matrix exponential representation $\xi^\mu(x, A(x)) = [\exp(-\hat{A}(x))]^\mu_\nu x^\nu$ (Eq. (2.40)).
- **Section 2c (`KappaMinkowski.lean`)**:
  - Four-dimensional $\kappa$-Minkowski Lie-algebra structure constants, explicit $4 \times 4$ matrices $\gamma(p)$, $\bar{\gamma}(p)$, $\rho(p)$, and $\bar{\rho}(p)$, first and second master equations, one-parameter family of gauge-invariant momenta $\pi_\mu(p, A)$ for all $\omega \in \mathbb{R}$, and explicit $\kappa$-Minkowski gauge-invariant coordinates $\xi^\mu$.
- **Sections 3a–3b and Appendix A (`SpatialGaugeAndSU2.lean`)**:
  - Purely spatial non-commutativity $\{t, \mathbf{x}\} = 0$, temporal gauge $\tau = t$, mass-shell root $p_0 = A_0 + \sqrt{m^2 + |\boldsymbol{\pi}|^2}$, reduced spatial Hamiltonian $\mathcal{H} = \sqrt{m^2 + |\boldsymbol{\pi}|^2} + A_0$, and reduced Hamilton equations.
  - Three-dimensional $\mathfrak{su}(2)$ non-commutativity $\{x^k, x^l\} = 2\alpha\varepsilon^{klm} x^m$, form factors $\chi(t)$ and $b(t)$, differential identity $2\partial_q b(q) + \chi(q)b(q) + 1 = 0$, matrix $\gamma^k_a(p)$ and proof of the first master equation, Appendix A derivation of $\bar{\boldsymbol{\pi}}(\mathbf{p}, \mathbf{A})$ and $\boldsymbol{\pi}(\mathbf{p}, \mathbf{A})$, zero-potential identity $\boldsymbol{\pi}|_{\mathbf{A}=0} = \mathbf{p}$, change of variables $\mathbf{k}$, reduced matrix $\tilde{\gamma}^i_j(k)$, gauge-invariant momentum $\tilde{\boldsymbol{\pi}}(\mathbf{k}, \mathbf{A})$, and deformed Kepler Hamiltonian.
- **Section 3c (`LambdaMinkowskiKepler.lean`, `LambdaMinkowskiTrajectories.lean`)**:
  - Three-dimensional $\lambda$-Minkowski (angular) non-commutativity, matrices $\boldsymbol{\gamma}(\mathbf{p})$, $\boldsymbol{\rho}(\mathbf{p})$, $\bar{\boldsymbol{\rho}}(\mathbf{p})$, first and second master equations, one-parameter family of gauge-invariant momenta $\pi_j(p, A)$, Darboux coordinates $\mathbf{X} = \bar{\boldsymbol{\rho}}(\mathbf{p})\mathbf{x}$ and $\mathbf{P} = \bar{\boldsymbol{\rho}}(\mathbf{p})\mathbf{p}$, and axial-symmetry solution transfer from commutative trajectories $(\mathbf{X}(t), \mathbf{P}(t))$ to $\lambda$-Minkowski trajectories $(\mathbf{x}(t), \mathbf{p}(t))$.
  - Deformed Coulomb–Kepler problem: deformed angular momentum $\mathbf{L} = \bar{\boldsymbol{\rho}}(\mathbf{p})\mathbf{L}_{(\mathbf{0})}$ and Laplace–Runge–Lenz vector $\mathbf{R} = \bar{\boldsymbol{\rho}}(\mathbf{p})\mathbf{R}_{(\mathbf{0})}$, Poisson commutation with $\mathcal{H}$, norm and third-component invariance, orthogonality $\mathbf{L}\cdot\mathbf{R} = 0$, Casimir magnitude relation, and full Poisson bracket algebra.
  - Exact closed-form trajectories for constant axial ($A_0 = E x^3$) and transverse ($A_0 = E x^1$) electric fields, together with parameter witnesses matching Figures 2 and 3.

### Scope Notes

- Differentiability and partial derivatives on phase space $\mathbb{R}^n \times \mathbb{R}^n$ (`(Fin n → ℝ) × (Fin n → ℝ)`) are formalized pointwise via Fréchet derivatives (`fderiv`).
- The general coordinate-invariance theorem is proved for any $\Delta = \bar{\rho}\bar{\gamma}$ (`coordTransformOfInv_satisfiesCoordGaugePDE` and `gaugeInvCoord_invariant`), together with the scalar form-factor identity $G(-s) = G(s)e^{-s}$ (`universalFormFactor_neg_eq_mul_exp_neg`). The universal power-series matrices $\gamma_{\mathbf{u}}(p) = G(\hat{p})$ and $\rho_{\mathrm{u}}(p) = G(-\hat{p})^{-1}$ and Eq. (2.40) ($\xi^\mu(x, A(x)) = [\exp(-\hat{A}(x))]^\mu_\nu x^\nu$) are scoped as representations via `universalFormFactor`, `universalCoordTransform` (`NormedSpace.exp (-C.adMatrix p)`), and `universalGaugeInvCoord`; the matrix functional-calculus specialization proving `universalCoordTransform` equals $\bar{\rho}_{\mathrm{u}}\bar{\gamma}_{\mathrm{u}}$ or directly satisfies `SatisfiesCoordGaugePDE` is not separately formalized.
- Infinitesimal gauge transformations `gaugeVarField` ($\delta_f A_\mu$), `gaugeVarPos` ($\delta_f x^\mu$), and `gaugeVarMom` ($\delta_f p_\mu$) are all defined, and Poisson gauge algebra closure $[\delta_f, \delta_g] = \delta_{\{f,g\}}$ is proved on particle coordinates (`gaugeVarPos_commutator`), while the analogous commutator identities on $A_\mu$ and $p_\mu$ are omitted.
- Numerical orbit plots in Figures 2 and 3 are represented analytically via exact closed-form trajectory theorems and parameter witnesses on the exact parameter values specified in the figure captions.

## Module Structure

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2412_10247.lean` | All | Root module exporting the formalization |
| `Papers/arxiv_2412_10247/MinkowskiPoisson.lean` | Sec. 1, 2a–2b | Minkowski metric, structure constants, Lie-Poisson bracket, Jacobi equivalence, commutative dynamics |
| `Papers/arxiv_2412_10247/GaugeInvariantMechanics.lean` | Sec. 1b, 2a–2b | Maurer–Cartan equation, Darboux coordinates, gauge algebra, action & Lagrangian gauge invariance |
| `Papers/arxiv_2412_10247/KappaMinkowski.lean` | Sec. 2c (with 2d) | 4D $\kappa$-Minkowski $\gamma, \bar{\gamma}, \rho, \bar{\rho}$, momenta $\pi_\mu^{(\omega)}$, coordinates $\xi^\mu$, Eq. (2.35) counterexample |
| `Papers/arxiv_2412_10247/GaugeInvariantCoordinates.lean` | Sec. 1b, 2d | Deformed field strength $\mathcal{F}_{\mu\nu}$, form factor $G(s)$, coordinate gauge PDE, $\exp(-\hat{A}(x))x$ |
| `Papers/arxiv_2412_10247/SpatialGaugeAndSU2.lean` | Sec. 3a–3b, App. A | Temporal gauge reduction, $\mathfrak{su}(2)$ $\gamma, b, \chi, \bar{\boldsymbol{\pi}}, \boldsymbol{\pi}, \mathbf{k}, \tilde{\gamma}, \tilde{\boldsymbol{\pi}}$, Kepler Hamiltonian |
| `Papers/arxiv_2412_10247/LambdaMinkowskiKepler.lean` | Sec. 3c | 3D $\lambda$-Minkowski Darboux map, axial solution transfer, deformed $\mathbf{L}, \mathbf{R}$ conservation & Poisson algebra |
| `Papers/arxiv_2412_10247/LambdaMinkowskiTrajectories.lean` | Sec. 3c | Exact trajectories in $A_0 = E x^3$ and $A_0 = E x^1$, Eq. (3.44) counterexample, Fig. 2 & 3 witnesses |

See `## Formalization Notes` for typographical and sign discrepancies identified in `arXiv:2412.10247v1` and their exact formalizations.
