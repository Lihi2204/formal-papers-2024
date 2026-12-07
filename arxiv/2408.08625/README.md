# Formalization of `arXiv:2408.08625v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, derivations, propositions, variational and hyperbolic reformulations, cross-section geometry optimization, travelling-wave reductions, and analytical scheme properties from *A geometrical Green-Naghdi type system for dispersive-like waves in prismatic channels* (`arXiv:2408.08625v3`).

All declarations reside strictly inside `namespace Papers.arxiv_2408_08625` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record five minor displayed formula and inequality discrepancies observed in `JFM_GavrilyukRicchiuto.tex` (`arXiv:2408.08625v3`), together with the sharp amended statements and compiling Lean counterexamples in `Papers.arxiv_2408_08625`.

1. **Transverse momentum flux in the dimensional 2D Saint-Venant equation (`JFM_GavrilyukRicchiuto.tex:166`, `\eqref{eq:1c}`)**
   - **Printed statement**: The third equation of `\eqref{dimensional}` writes $(hv)_t + (huv)_x + (hu^2 + gh^2/2)_y = -gh b_y$, placing $h u^2$ inside the $y$-flux derivative instead of $h v^2$.
   - **Discrepancy and repair**: Under the anisotropic shallow-water scaling on lines 186–190, the dimensionless transverse momentum equation `\eqref{eq:2c}` corresponds to $(hv)_t + (huv)_x + (hv^2 + gh^2/2)_y = -gh b_y$, not $(hu^2 + gh^2/2)_y$.
   - **Lean verification**: `Papers.arxiv_2408_08625.isSaintVenant2DDimensional_rescaled_iff` proves the exact scaling equivalence for `IsSaintVenant2DDimensional` with $(hv^2 + gh^2/2)_y$, and `Papers.arxiv_2408_08625.printed_eq1c_counterexample` (`SaintVenantAveraging.lean`) constructs a smooth positive-depth stationary shear flow ($h = 1, u = y, v = 0, b = 0$ on $[0, l]$ with $l > 0$) satisfying both `IsSaintVenant2DDimensional`, `IsSaintVenant2DDimensionless`, and zero wall fluxes, on which $\partial_y(hu^2 + gh^2/2)|_{y=l/2} = l \neq 0 = -gh b_y$.

2. **Conjugate root ordering in the composite travelling-wave example (`JFM_GavrilyukRicchiuto.tex:826`)**
   - **Printed statement**: For $(\tau_1, \tau_2, \tau_3) = (1\,\mathrm{m}^{-1}, 1.3\,\mathrm{m}^{-1}, 1.301\,\mathrm{m}^{-1})$ and $\chi = 0.4\,\mathrm{m}^4$, the text writes $\tau_\star = 1.30050031985595\,\mathrm{m}^{-1} < \tau_1$.
   - **Discrepancy and repair**: Since $\tau_1 = 1$, the computed value $\tau_\star \approx 1.30050031985595$ satisfies $\tau_\star > \tau_1$ (lying in $(\tau_2, \tau_3) = (1.3, 1.301)$, as required by the stability criterion on line 808 selecting the root closest to $\tau_2$). More generally, for any $0 < \tau_1 < \tau_2 < \tau_3$, the generalized Rankine–Hugoniot cubic `rhCubic` has one negative root and two positive roots in $(\tau_1, \tau_2)$ and $(\tau_2, \tau_3)$, so every positive root satisfies $\tau_1 < \tau_\star$.
   - **Lean verification**: `Papers.arxiv_2408_08625.genRankineHugoniot_pos_gt_tau1` proves $\tau_1 < \tau_\star$ for every positive generalized Rankine–Hugoniot root, and `Papers.arxiv_2408_08625.composite_wave_tau_star_counterexample` (`TravellingWaves.lean`) certifies the unique root $\tau_\star \in (1.3, 1.301)$ within $10^{-13}$ of `1.30050031985595`, proves it is closer to $\tau_2 = 1.3$ than the root in $(1, 1.3)$, and proves $1 < \tau_\star$.

3. **Lower norm-equivalence constant in Proposition 3 (`JFM_GavrilyukRicchiuto.tex:952`)**
   - **Printed statement**: Following the two-sided $H^1$ norm equivalence for the elliptic-hyperbolic variational form, the text states the parameter requirement as $C_{\max} \ge \max(1, h_{\min} h_{\max} / \chi)$ and $C_{\max} \le \min(1, h_{\min} h_{\max} / \chi)$.
   - **Discrepancy and repair**: The second inequality is a typographical slip for the lower-bound constant $0 < C_{\min} \le \min(1, h_{\min} h_{\max} / \chi)$ appearing on the left-hand side of line 944. Whenever $h_{\min} h_{\max} \ne \chi$, the printed pair of inequalities on $C_{\max}$ cannot hold simultaneously.
   - **Lean verification**: `Papers.arxiv_2408_08625.ehsVariationalIntegral_norm_equiv` proves the two-sided norm-equivalence bounds with distinct $C_{\min} \le \min(1, h_{\min} h_{\max} / \chi)$ and $C_{\max} \ge \max(1, h_{\min} h_{\max} / \chi)$, and `Papers.arxiv_2408_08625.prop3_printed_cmax_bound_counterexample` (`prop3_printed_cmax_bound_counterexample_concrete` for $(h_{\min}, h_{\max}, \chi) = (1, 2, 1)$ in `EllipticHyperbolic.lean`) proves the printed $C_{\max}$ inequalities are unsatisfiable.

4. **Missing $l^{-1}$ prefactor on the boundary term in Appendix B (`JFM_GavrilyukRicchiuto.tex:1842`)**
   - **Printed statement**: Averaging `\eqref{important_relation}` across $[0, l]$ gives $\overline{M \frac{d\sigma}{dy}} = -\overline{\left(\frac{\partial N}{\partial \tau} - \frac{D}{Dt}\left(\frac{\partial N}{\partial \dot{\tau}}\right)\right)\frac{d\sigma}{dy}} + \left.\sigma(y)\frac{\partial N}{\partial \tau}\right|_0^l$, omitting the transverse-averaging factor $l^{-1}$ in front of the integrated derivative term.
   - **Discrepancy and repair**: Since $\overline{f} = l^{-1} \int_0^l f(y)\,dy$, the exact identity carries the factor $l^{-1}$ on the boundary contribution: $\overline{M \sigma'} = -\frac{\delta \mathcal{L}}{\delta \tau} + l^{-1} \overline{S}\,\partial_\tau N(\tau, \dot{\tau}, l)$ (Proposition 1 remains unaffected because $\overline{S} = 0$ in the symmetric case and $l^{-1} \mathcal{O}(\varepsilon^\beta) = \mathcal{O}(\varepsilon^\beta)$ for fixed $l > 0$).
   - **Lean verification**: `Papers.arxiv_2408_08625.transverseAvg_hydrodynamicM_eq_neg_variationalDeriv_add_boundary` proves the exact identity with the $l^{-1}$ factor, and `Papers.arxiv_2408_08625.appendix_b_boundary_factor_counterexample` (`VariationalDerivation.lean`) exhibits a smooth positive-depth mass-conserving channel on $[0, 2]$ ($b(y) = y$, $\overline{h}(t, x) = 20 + t$, $u(t, x) = -x / (20 + t)$) where the un-divided boundary expression disagrees with $\overline{M \sigma'} + \delta \mathcal{L} / \delta \tau$.

5. **Missing $h$ factor on $\phi$ in the Appendix C.1 spatial residual (`JFM_GavrilyukRicchiuto.tex:1881`, `\eqref{eq:UEH1}`)**
   - **Printed statement**: Setting $U_{\textsf{EH}} = (h, hu)^T$ in `\eqref{eq:UEH}`, `\eqref{eq:UEH1}` prints $\Psi_{\textsf{SW}} = ((hu)_x, (hu^2 + gh^2/2)_x - \phi)^T$, omitting the depth factor $h$ in front of $\phi$.
   - **Discrepancy and repair**: Consistent with `\eqref{eq:HES}` (line 922: $(hu)_t + (hu^2 + gh^2/2)_x = h\phi$) and the explicit multistage scheme `\eqref{eq:EH-steps}`, the second component of $\Psi_{\textsf{SW}}$ is $(hu^2 + gh^2/2)_x - h\phi$.
   - **Lean verification**: `Papers.arxiv_2408_08625.ehHypResidual` incorporates `- h t x * φ t x` so `ehConservativeLaw_of_isEllipticHyperbolicGGNSolution` holds (`\partial_t U_{\mathrm{EH}} + \Psi_{\mathrm{SW}} = 0`), while `Papers.arxiv_2408_08625.printed_eqUEH1_counterexample_of_solution` proves the printed `- \phi` expression fails whenever $h \ne 1$ and $\phi \ne 0$, and `Papers.arxiv_2408_08625.printed_eqUEH1_counterexample` (`EllipticHyperbolic.lean`) exhibits $g = 1$, $\chi = 1$, $h(t, x) = 2$, $u(t, x) = t e^{2x}$, $\phi(t, x) = e^{2x}$ satisfying positivity and the elliptic PDE everywhere on $\mathbb{R}^2$ and the repaired hyperbolic law everywhere on $\{0\} \times \mathbb{R}$, on which the printed `- \phi` second component fails to vanish at every $(0, x)$.

## Source & Attribution

- **Title**: *A geometrical Green-Naghdi type system for dispersive-like waves in prismatic channels*
- **Author(s)**: Sergey Gavrilyuk, Mario Ricchiuto
- **Copyright**: Copyright © 2025 Sergey Gavrilyuk, Mario Ricchiuto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.08625 (`arXiv:2408.08625v3`); arXiv physics.flu-dyn (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

- **Formalized mathematics**: Sections 2–4 and Appendices A–C (2D Saint-Venant scaling, transverse and Favre averaging, potential-vorticity conservation, irrotational $\mathcal{O}(\varepsilon^2)$ / $\mathcal{O}(\varepsilon^4)$ bounds, Propositions 1 and 2, triangular and trapezoidal $\chi$ formulas and global optimization, Galilean invariance, Lagrangian variational structure and energy conservation, linear dispersion and Lemoine bore-wavelength matching, solitary and periodic/composite travelling waves and generalized Rankine–Hugoniot root localization, elliptic-hyperbolic PDE equivalence and Proposition 3 coercivity/Lax–Milgram solvability on $H^1_0(\Omega)$ via `TauCeti.W1p0`, hyperbolic relaxation eigenstructure and real diagonalizability, augmented Lagrangian, and exact stiff ODE/Residual Distribution/CFL properties), plus the analytical trapezoidal wet-depth inversion and parabolic amplitude average formulas used in Section 5.4.
- **Unformalized empirical/numerical parts**: Mesh-convergence experiments, `SciPy`/2D shallow-water numerical runs, and laboratory comparison plots in Section 5 are computational/experimental tests rather than mathematical theorems and are not formalized.
- **Regularity & domain conventions**: Smoothness ($C^1$/$C^2$/$C^3$) and positivity ($h > 0$, $1 - \tau \sigma' > 0$) assumptions left implicit in PDE/variational manipulations are stated explicitly in the Lean theorem signatures. Five minor displayed formula/inequality statement discrepancies discovered in `arXiv:2408.08625v3` are documented with compiling counterexamples in `## Formalization Notes`.

## Modules

| Module | Source Coverage | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2408_08625/Defs.lean` | Sec. 2.1–2.2, App. A | Differential/variational operators, simplified gGN PDEs, transverse & Favre averaging, $S$, $\sigma$, $\chi$, symmetry theorem $\overline{S} = 0$ |
| `Papers/arxiv_2408_08625/SaintVenantAveraging.lean` | Sec. 2, Sec. 2.1 | 2D Saint-Venant scaling equivalence, eq. (1c) counterexample, Leibniz averaging, vorticity transport/conservation, irrotational $\mathcal{O}(\varepsilon^2)$/$\mathcal{O}(\varepsilon^4)$ bounds |
| `Papers/arxiv_2408_08625/VariationalDerivation.lean` | Sec. 2.2, App. B | Transverse velocity $v$, pressure profile $M$, $\overline{h^2}$ expansion, Proposition 1 + App. B $l^{-1}$ identity & counterexample, Proposition 2 |
| `Papers/arxiv_2408_08625/ChannelSections.lean` | Sec. 2.3, Sec. 5.4 | Triangular & trapezoidal $\chi$ from integrals, mirror symmetry, asymmetry sub-optimality, global maxima $1/480$ and $(3373+287\sqrt{41})/1920000$, wet-depth inversion |
| `Papers/arxiv_2408_08625/ConservationAndDispersion.lean` | Sec. 3.1–3.3 | Galilean invariance, depth/inverse-depth variational equivalence, exact energy conservation, linear dispersion, phase-speed monotonicity, Lemoine wavenumber |
| `Papers/arxiv_2408_08625/TravellingWaves.lean` | Sec. 3.4–3.5 | Solitary-wave ODE & supercritical peak root, celerity relation, periodic ODE bridge, generalized Rankine–Hugoniot cubic, 3-root exhaustion & $\tau_\star$ counterexample |
| `Papers/arxiv_2408_08625/EllipticHyperbolic.lean` | Sec. 4.1, App. C | Acceleration identity, elliptic-hyperbolic PDE equivalence, Proposition 3 coercivity & Lax–Milgram on `TauCeti.W1p0`, $C_{\max}$ & eq. (C2) counterexamples, multistage/CFL bounds |
| `Papers/arxiv_2408_08625/HyperbolicRelaxation.lean` | Sec. 4.2, App. C | Augmented hyperbolic system, $\mu \to \infty$ recovery, $4\times 4$ Fréchet Jacobian & complete real hyperbolicity, energy conservation, stiff ODE semigroup & RD splitting |
| `Papers/arxiv_2408_08625.lean` | Umbrella | Publicly re-exports all eight modules |
