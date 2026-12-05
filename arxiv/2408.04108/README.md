# Mathematical Modelling of the Vitamin C Clock Reaction: A Study of Two Kinetic Regimes

Formalization in Lean 4 of Aliya Alsaleh, David J. Smith, and Sara Jabbari, *"Mathematical modelling of the vitamin C clock reaction: a study of two kinetic regimes"* (`arXiv:2408.04108`).

## Formalization Notes

1. **Appendix B dimensional switchover time factor (`Author_tex.tex`, line 871)**:
   - **Source statement**: In the very high hydrogen peroxide regime ($\rho = \epsilon^{-2}\hat{\rho}$), after obtaining the dimensionless switchover time
     $$\tau_{sw} = \frac{(1 - \sigma\phi)(1 + \beta)^2}{\beta\gamma\sigma^2}$$
     (line 867) under the time rescaling $t = \epsilon^{-1}\tau$ (line 857) with $t = t^*/(k_1 c_0)$ (`\label{eq:scalings}`, line 131) and $\epsilon\gamma = k_3/k_1$, $\beta = k_4/k_2$, $\sigma = n_0/c_0$, $\phi = \iota_0/n_0$ (`\label{eq:dimpara}`, line 149), line 871 states:
     $$t_{sw} = \frac{c_0 - \phi n_0}{(k_3/k_1)(k_4/k_2)(1 + (k_4/k_2))^{-2} n_0^2}.$$
   - **Note**: Converting $\tau_{sw}$ back to dimensional time via $t_{sw} = (\epsilon k_1 c_0)^{-1} \tau_{sw}$ cancels the factor $k_1^{-1}$ in $\gamma = k_3/(\epsilon k_1)$, yielding $k_3$ rather than $k_3/k_1$ in the denominator:
     $$t_{sw} = \frac{c_0 - \phi n_0}{k_3 (k_4/k_2)(1 + k_4/k_2)^{-2} n_0^2}.$$
     The expression printed on line 871 equals $k_1 \cdot (\epsilon k_1 c_0)^{-1} \tau_{sw}$ and thus differs from the exact dimensional switchover time by a factor of $k_1$ whenever $k_1 \ne 1$ (and is dimensionless rather than carrying units of time).
   - **Formalization**: Both the corrected dimensional formula `vhpDimensionalTsw` and the literal printed expression `vhpDimensionalTswPaperFormula` are formalized in `Papers/arxiv_2408_04108/HighHPLateAndVHP.lean`, along with the exact conversion `vhpDimensionalTsw_eq`, the scaling identity `vhpDimensionalTswPaperFormula_eq`, and the concrete counterexample `vhpDimensionalTsw_counterexample` ($k_1 = 100, k_3 = 1, k_2 = k_4 = 10^{-4}, c_0 = 1, \iota_0 = 1/10, d_0 = 4/5, p_0 = 10^6$).

## Source & Attribution

- **Title**: *Mathematical modelling of the vitamin C clock reaction: a study of two kinetic regimes*
- **Author(s)**: Aliya Alsaleh, David J. Smith, Sara Jabbari
- **Copyright**: Copyright © 2024 Aliya Alsaleh, David J. Smith, Sara Jabbari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.04108 (`arXiv:2408.04108`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, conservation law, ODE rescaling, matched asymptotic leading-order system, closed-form trajectory solution, switchover-time formula, asymptotic bound, and equilibrium/Jacobian stability calculation in Sections 2–4 and Appendix B of `arXiv:2408.04108` (`Author_tex.tex`) is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2408_04108`. Empirical tabletop measurements, webcam RGB image processing, Nelder–Mead parameter fitting, and bootstrap confidence intervals in Section 5 (`Experimental testing`) and numerical ODE plots in Appendix A (`fig:Comparison-M-Ia`) are experimental/numerical components outside the mathematical scope of this formalization. A factor-of-$k_1$ discrepancy in the dimensional switchover time printed in Appendix B (line 871) is documented with a compiling counterexample and exact formula in `## Formalization Notes`.

## Module Overview

- [`Papers/arxiv_2408_04108.lean`](Papers/arxiv_2408_04108/): Root module re-exporting all formalization components.
- [`Papers/arxiv_2408_04108/ModelFormulation.lean`](Papers/arxiv_2408_04108/ModelFormulation.lean): Five-species mass-action ODE system (`eq:M-HP-nondim`), conservation of total atomic iodine $D(t) + Q(t) + 2I(t) = n_0 := 2\iota_0 + d_0$, reduction to the four-variable dimensional ODE system (`eq:update5fullmodel`), nondimensionalization scalings (`eq:scalings`, `eq:dimpara`), and exact equivalence with the dimensionless ODE system (`eq:5fullmodelnond`, `eq:nondim_init`).
- [`Papers/arxiv_2408_04108/ModerateHPInitial.lean`](Papers/arxiv_2408_04108/ModerateHPInitial.lean): Moderate hydrogen peroxide regime ($\rho = O(1)$, Section 3.1–3.3): rescaling $Q = \epsilon\tilde{Q}$ (`eq:M-HPrscl`), Region I initial-adjustment conservation $C_0 = \sigma(I_0 - \phi) + 1$, closed-form solutions and $t \to \infty$ limits, Region Ia hypoiodous-acid quasi-equilibrium ($\tau = \epsilon t, I = \epsilon^2\tilde{I}$) and $\tau \to \infty$ limits, Region II induction period ($T = \epsilon^2 t$), and dimensionless and dimensional switchover-time formulas $T_{sw}$ and $t_{sw}^{\text{M-HP}}$.
- [`Papers/arxiv_2408_04108/ModerateHPLate.lean`](Papers/arxiv_2408_04108/ModerateHPLate.lean): Moderate hydrogen peroxide corner and equilibration layers (Section 3.4–3.5): Region III crossover rescaling, conservation $\bar{C}_0 - \sigma\bar{I}_0 = -\bar{\rho}^2\bar{t}$, Riccati ODE and error-function closed-form solutions (`TauCeti.Real.erf`), $\bar{t} \to +\infty$ decay, Region IV slow-timescale rescaling, inductive vanishing $C_n(T) = 0$ to all orders, logistic ODE and closed-form solutions for $(P_0, \tilde{Q}_0, I_0)$, and the $T \to +\infty$ equilibration dichotomy ($2\rho b_1 - \sigma > 0 \iff p_0 > n_0/2 + c_0 - \iota_0$ vs $2\rho b_1 - \sigma < 0$).
- [`Papers/arxiv_2408_04108/HighHPInduction.lean`](Papers/arxiv_2408_04108/HighHPInduction.lean): High hydrogen peroxide regime ($\rho = \epsilon^{-1}\hat{\rho}$, Section 4.1–4.2): Region I logarithmic solution for $\tilde{Q}_0(t)$ and linear-growth asymptote, Region II induction rescaling ($I = \epsilon\tilde{I}, t = \epsilon^{-1}\tau$), discriminant positivity $a^2 - 4\gamma\sigma\hat{\rho} > 0$, closed-form hyperbolic-tangent and logarithmic solutions for $(Q_0, C_0, \tilde{I}_0)$, exponential-approximation switchover time $\tau_{sw}$, $O(x^2)$ asymptotic expansion in $x = 4\gamma\sigma\hat{\rho}/a^2$, AM–GM upper bound $\sigma/(4(1+\beta))$, and simplified/heuristic dimensional switchover-time formulas (`eq:H-HP-tsw-dim-simplified2`, `eq:H-HP-tsw-simplified`).
- [`Papers/arxiv_2408_04108/HighHPLateAndVHP.lean`](Papers/arxiv_2408_04108/HighHPLateAndVHP.lean): High hydrogen peroxide corner and equilibration layers (Section 4.3–4.4) and very high hydrogen peroxide regime ($\rho = \epsilon^{-2}\hat{\rho}$, Appendix B): Region III steady-state $Q_0^{ss}$ and error-function corner solution, Region IV unique equilibrium $(0, 1/2)$, $2 \times 2$ Jacobian characteristic polynomial and eigenvalues $0$ and $-\hat{\rho}(1+\beta)$ with slow and stable tangent eigenvectors, terminal quasi-steady rational solutions, and Appendix B Region I/II solutions showing $p_0$-independence of the switchover time.
- `## Formalization Notes`: Formalization notes on the Appendix B dimensional switchover time formula (`sec:AppVHP`, line 871).
