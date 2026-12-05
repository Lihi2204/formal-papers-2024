# Formalization of `arXiv:2409.04595`

Lean 4 formalization of Renebeth B. Payod and Vasil A. Saroka, *"On a Solution to the Dirac Equation with a Triangular Potential Well"* (`arXiv:2409.04595`, DOI `10.1063/5.0214567`).

## Formalization Notes

Mathematical discrepancies identified in `manuscript.tex` (`arXiv:2409.04595`, DOI `10.1063/5.0214567`, Renebeth B. Payod and Vasil A. Saroka, *"On a Solution to the Dirac Equation with a Triangular Potential Well"*) together with compiling counterexamples under all standing assumptions and the amended theorems formalized in `Papers/arxiv_2409_04595/`.

1. **Missing factor of $2$ in the $\vec{\alpha}$ anticommutation relation (`manuscript.tex`, Section II, line 152)**
   - **Compiled statement**: Line 152 writes $\alpha_i^2 = \beta^2 = I_{4\times 4}$, $\{\alpha_i, \beta\} = 0$, and $\{\alpha_i, \alpha_j\} = \delta_{ij} I_{4\times 4}$ for $i, j = 1, 2, 3$.
   - **Note**: For $i = j$, $\{\alpha_i, \alpha_i\} = 2\alpha_i^2 = 2 I_{4\times 4} \neq I_{4\times 4}$.
   - **Counterexample and formalization**: Disproved at $i = j = 0$ in `Papers.arxiv_2409_04595.erratum_alpha_anticomm_not_one` and repaired to $\{\alpha_i, \alpha_j\} = 2\delta_{ij} I_{4\times 4}$ in `Papers.arxiv_2409_04595.paperAlpha_mul_add_mul_swap` (`Papers/arxiv_2409_04595/DiracMatrices.lean`).

2. **Block sign of $\gamma^5 = -i \gamma^0 \gamma^1 \gamma^2 \gamma^3$ (`manuscript.tex`, Section II, lines 153–159)**
   - **Compiled statement**: Lines 153–159 define $\gamma^5 = -i \gamma^0 \gamma^1 \gamma^2 \gamma^3$ for the $\gamma^\mu$ representation in Eq. (2) and display $\gamma^5 = \mathrm{diag}(-I, I)$ in Eq. (5).
   - **Note**: For the matrices in Eq. (2), $-i \gamma^0 \gamma^1 \gamma^2 \gamma^3 = \mathrm{diag}(I, -I)$ (consistent with assigning the upper chiral block to valley $\mathbf{K}$ and the lower block to valley $\mathbf{K}'$ in Eq. (3)), whereas $+i \gamma^0 \gamma^1 \gamma^2 \gamma^3 = \mathrm{diag}(-I, I)$.
   - **Counterexample and formalization**: Disproved in `Papers.arxiv_2409_04595.erratum_gamma5_block_sign` and repaired in `Papers.arxiv_2409_04595.paperGamma5_eq` and `Papers.arxiv_2409_04595.pos_I_gamma_prod_eq` (`Papers/arxiv_2409_04595/DiracMatrices.lean`).

3. **Sign of the $\kappa_y^2 - \alpha^2$ term in the second-order $x$-ODE (`manuscript.tex`, Section II, line 186, Eq. (11))**
   - **Compiled statement**: Equation (11) prints
     $$\partial_{xx}\phi_B - \frac{F}{\alpha}\partial_x\phi_B \pm \left(\frac{F\kappa_y}{\alpha} + \kappa_y^2 - \alpha^2\right)\phi_B = 0,$$
     giving $+\kappa_y^2 - \alpha^2$ in valley $\mathbf{K}$ (upper sign) and $-\kappa_y^2 + \alpha^2$ in valley $\mathbf{K}'$ (lower sign).
   - **Note**: Eliminating $\phi_A = (\partial_x \phi_B \mp \kappa_y \phi_B)/(i\alpha)$ between Eqs. (9) and (10) gives $\partial_{xx}\phi_B - \frac{F}{\alpha}\partial_x\phi_B + \left(\pm\frac{F\kappa_y}{\alpha} - \kappa_y^2 + \alpha^2\right)\phi_B = 0$ in both valleys, which is also the expression used in Eq. (12) after substituting $\xi = \alpha/F$.
   - **Counterexample and formalization**: Disproved in valley $\mathbf{K}$ at $F = 1, \kappa_y = 0, \varepsilon = 0, x = 1$ in `Papers.arxiv_2409_04595.erratum_phiB_second_order_x_literal_K_valley` and repaired in `Papers.arxiv_2409_04595.SolvesValleyDirac.phiB_second_order_x_ode` (`Papers/arxiv_2409_04595/ElectricFieldODE.lean`).

4. **Missing valley sign $\pm$ in the regularizing phase of the dispersion equation (`manuscript.tex`, Section II, line 279, Eq. (30))**
   - **Compiled statement**: Equation (30) writes $\exp\bigl(\frac{i F (\xi_1^2 + \xi_2^2)}{2}\bigr) M(\xi_2) R(\xi_1, \pm\mu, \pm\nu, \lambda) = 0$ with a fixed $+$ sign in the exponential factor for both valleys.
   - **Note**: Because the gauge phase of $\phi_B$ in Eq. (21) carries $\exp(\pm i F \xi^2 / 2)$ ($+$ in valley $\mathbf{K}$, $-$ in valley $\mathbf{K}'$), canceling the complex phase of the boundary determinant $R(\xi_1)V(\xi_2) - R(\xi_2)V(\xi_1)$ so that the regularized product is purely real requires $\exp\bigl(\pm \frac{i F (\xi_1^2 + \xi_2^2)}{2}\bigr)$ ($+$ in valley $\mathbf{K}$, $-$ in valley $\mathbf{K}'$).
   - **Counterexample and formalization**: Disproved in valley $\mathbf{K}'$ at $F = 1 \neq 0, \kappa_y = 0, \varepsilon = 1 / 2, L = 1 > 0$ in `Papers.arxiv_2409_04595.erratum_dispersion_fixed_plus_phase_KPrime` (`Papers/arxiv_2409_04595/ChiralAnomaly.lean`) and repaired for both valleys with the valley sign $\mathrm{sign}(v)$ in `Papers.arxiv_2409_04595.im_cexp_mul_rvDispersionDet_eq_zero` (`Papers/arxiv_2409_04595/ElectricFieldModes.lean`).

5. **Valley sign of the phase shift $\varphi$ in the zero-field bulk spinor (`manuscript.tex`, Section III.A, lines 319–329, Eq. (38))**
   - **Compiled statement**: Lines 319–329 write $\phi_A = \pm \frac{1}{\sqrt{L}} \cos[\kappa_x(L/2 - x) + \varphi]$ with $+\varphi = +\arcsin(\kappa_y / \sqrt{\kappa_y^2 + \kappa_x^2})$ for both valleys $\mathbf{K}$ and $\mathbf{K}'$.
   - **Note**: In Eq. (31), $-i\partial_x \phi_B \pm i \kappa_y \phi_B = \varepsilon \phi_A$ carries $+\kappa_y$ in valley $\mathbf{K}$ and $-\kappa_y$ in valley $\mathbf{K}'$. Substituting $\phi_B = -\frac{i}{\sqrt{L}}\sin[\kappa_x(L/2 - x)]$ yields $\phi_A = \pm\frac{1}{\sqrt{L}}\cos[\kappa_x(L/2 - x) \mp \varphi]$, so $+\varphi$ holds in valley $\mathbf{K}'$ whereas valley $\mathbf{K}$ requires $-\varphi$.
   - **Counterexample and formalization**: Disproved in valley $\mathbf{K}$ at $L = \pi, n = 1, \kappa_y = 1, x = 0$ in `Papers.arxiv_2409_04595.erratum_bulkSpinor_literal_K_valley` and repaired with $-\mathrm{sign}(v)\varphi$ in `Papers.arxiv_2409_04595.bulkModeSpinor` and `Papers.arxiv_2409_04595.isValleyDiracMode_bulkModeSpinor` (`Papers/arxiv_2409_04595/BulkModes.lean`).

## Source & Attribution

- **Title**: *On a solution to the Dirac equation with a triangular potential well*
- **Author(s)**: Renebeth B. Payod, Vasil A. Saroka
- **Copyright**: Copyright © 2024 Renebeth B. Payod, Vasil A. Saroka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.04595 (`arXiv:2409.04595`); DOI: https://doi.org/10.1063/5.0214567; *Journal of Mathematical Physics* 65, 113505 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, differential reductions, special-function series, boundary-value eigenmodes, dispersion relations, asymptotic edge-localization limits, and chiral reflection symmetries in `manuscript.tex` (`arXiv:2409.04595`, Sections II and III.A–III.D, together with the analytical structure of Figures 1 and 2) are formalized and proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry` placeholders. Qualitative complex-plane color plots in Figure 2(b, c) are represented via the exact Taylor expansions, double-zero characterization of $V$ at the origin, $C_3$ rotational symmetry, and non-reducibility to Airy functions.

## Module Map

- [`Papers/arxiv_2409_04595.lean`](Papers/arxiv_2409_04595/): Umbrella module re-exporting all formalization leaves under `namespace Papers.arxiv_2409_04595`.
- [`Papers/arxiv_2409_04595/DiracMatrices.lean`](Papers/arxiv_2409_04595/DiracMatrices.lean): $4 \times 4$ Dirac $\gamma^\mu$ matrices, $Cl(1,3)$ Clifford algebra representation (`TauCeti.realCliffordForm 1 3`), velocity and mass matrices $\vec{\alpha}, \beta$, chirality $\gamma^5$ (`TauCeti.diracChirality`), valley projectors, $(3+1)$-dimensional covariant and Hamiltonian Dirac equations, plane-wave reduction to $2 \times 2$ valley Dirac ODEs, and hard-wall boundary conditions.
- [`Papers/arxiv_2409_04595/RVFunctions.lean`](Papers/arxiv_2409_04595/RVFunctions.lean): Recursive power-series coefficients, entire convergence on $\mathbb{C}$, analyticity, termwise differentiation, governing second-order ODE, linear independence of $R(z, \mu, \nu, \lambda)$ and $V(z, \mu, \nu, \lambda)$, Schwarz reflection, double zero of $V$ at the origin, and geometric tail remainder estimates.
- [`Papers/arxiv_2409_04595/AiryComparison.lean`](Papers/arxiv_2409_04595/AiryComparison.lean): Abramowitz–Stegun §10.4 fundamental Airy solutions, exact linear relations with `TauCeti.airyAi` and `TauCeti.airyBi`, simplified three-term recurrence at $(\mu, \nu, \lambda) = (0, 0, -1)$, $C_3$ rotational symmetry (`rvR_c3_symm`, `rvV_c3_symm`), and non-membership of $R$, $V$, and their first derivatives in the $\mathbb{C}$-linear span of Airy functions.
- [`Papers/arxiv_2409_04595/BulkModes.lean`](Papers/arxiv_2409_04595/BulkModes.lean): Zero-field ($F = 0$) bulk modes (Section III.A), hyperbolic and standing-wave representations, vanishing of spurious $\varepsilon^2 = \kappa_y^2$ modes, transverse momentum quantization $\kappa_x = \pi n / L$, normalized bulk spinors, and one-dimensional eigenspace completeness.
- [`Papers/arxiv_2409_04595/ZeroEnergyEdgeModes.lean`](Papers/arxiv_2409_04595/ZeroEnergyEdgeModes.lean): Zero-field zero-energy edge modes (Section III.B), sublattice polarization, exact $L^2([-L/2, L/2])$ normalization, $\kappa_y \to 0$ delocalization, opposite-sublattice boundary modes, charge conjugation $\Xi = \sigma_x K$, non-Majorana property, and valley-flip substitution.
- [`Papers/arxiv_2409_04595/ElectricFieldODE.lean`](Papers/arxiv_2409_04595/ElectricFieldODE.lean): Electric-field ($F \neq 0$) shifted coordinates $\alpha = \varepsilon + F x$ and $\xi = \varepsilon/F + x$, sublattice-$A$ elimination, second-order $x$-ODE and $\xi$-ODE, two-stage exponential gauge transformations, IVP uniqueness, Wronskian conservation, and general two-parameter $R,V$ spinor solution.
- [`Papers/arxiv_2409_04595/ElectricFieldModes.lean`](Papers/arxiv_2409_04595/ElectricFieldModes.lean): Hard-wall boundary elimination, ratio-free mode profile $M(\xi)$, $L^2([-L/2, L/2])$ normalized electric-field spinors, dispersion determinant $\Delta_v(F, \kappa_y, \varepsilon, L)$, regularizing phase reality identity, and joint non-vacuity witness.
- [`Papers/arxiv_2409_04595/ChiralAnomaly.lean`](Papers/arxiv_2409_04595/ChiralAnomaly.lean): Closed-form evaluation of $R$ and $V$ at $\kappa_y = 0$, trigonometric $\kappa_y = 0$ solutions, equidistant field-independent energy ladder $\varepsilon_n = \pi n / L$ with normalized spinors, and $1+1$ chiral anomaly structure of the $n = 0$ band (Section III.C and Figure 1(b)).
- `## Formalization Notes`: Verified mathematical discrepancies in the source preprint with compiling counterexamples and amended theorems.
