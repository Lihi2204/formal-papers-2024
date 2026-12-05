# Rapid state-recrossing kinetics in non-Markovian systems (`arXiv:2403.06604v1`)

## Formalization Notes

1. **Sign of `\nabla_y V(x, y)` in the dimensional Markovian embedding (`Article.tex:187`, Eq. `(A3)`)**
   - **Compiled statement (`arXiv:2403.06604v1`)**: With extended potential
     $$V(x, y) = U(x) + \frac{\gamma}{2\tau_\Gamma}(y - x)^2$$
     (`Article.tex:191`), Eq. `(A3)` (`Article.tex:186-188`) is written as
     $$m\ddot{x} = -\nabla_x V(x, y), \qquad 0 = -\gamma \dot{y} + \nabla_y V(x, y) + \xi.$$
   - **Note**: Since $\nabla_y V(x, y) = +\frac{\gamma}{\tau_\Gamma}(y - x)$, the printed
     `+\nabla_y V(x, y)` sign corresponds to the unstable linear ODE
     $\dot{y} = +\frac{1}{\tau_\Gamma}(y - x) + \frac{1}{\gamma}\xi$ rather than the damped
     relaxation equation
     $$0 = -\gamma \dot{y} - \nabla_y V(x, y) + \xi \iff \dot{y} = -\frac{1}{\tau_\Gamma} y + \frac{1}{\tau_\Gamma} x + \frac{1}{\gamma}\xi,$$
     which is the equation needed both to recover Eq. `(1)` upon eliminating
     $y(t)$ and to match the authors' own dimensionless rescaled system in Eq. `(A4)`
     (`Article.tex:196`):
     $$\dot{\tilde{y}}(\tilde{t}) = -\frac{\tau_{\mathrm{D}}}{\tau_\Gamma}\tilde{y}(\tilde{t}) + \frac{\tau_{\mathrm{D}}}{\tau_\Gamma}\tilde{x}(\tilde{t}) + \tilde{\xi}(\tilde{t}).$$
   - **Counterexample & Lean formalization**:
     `Papers.arxiv_2403_06604.markovianEmbedding_source_sign_counterexample` in
     [`MarkovianEmbedding.lean`](Papers/arxiv_2403_06604/MarkovianEmbedding.lean) exhibits unit parameters
     `m = U_0 = L = \gamma = \tau_\Gamma = k_{\mathrm{B}} T = 1` and smooth trajectories
     `x(t) = t^2 / 2`, `y(t) = 1`, `\xi(t) = -1` satisfying the printed `+\nabla_y V(x, y)`
     equation at `t = 0` while violating Eq. `(A4)` (`SatisfiesRescaledMarkovianEmbedding`).
     The corrected dissipative equation `0 = -\gamma \dot{y} - \nabla_y V(x, y) + \xi` is
     formalized in `SatisfiesMarkovianEmbedding` and proved equivalent to Eq. `(1)` and Eq. `(A4)`
     in `gle_of_markovianEmbedding` and `rescaledMarkovianEmbedding_of_markovianEmbedding`.

2. **Dummy-variable notation in the rescaled GLE noise term (`Article.tex:172`, Eq. `(A1)`)**
   - **Compiled statement (`arXiv:2403.06604v1`)**: The additive noise term at the end of
     Eq. `(A1)` is printed as `+\tilde{F}_{\mathrm{R}}(\tilde{t}')` using the integration variable
     `\tilde{t}'` rather than the evaluation time `\tilde{t}`.
   - **Lean formalization**: `SatisfiesRescaledGLE` and `rescaledGLE_of_gle` in
     [`MarkovianEmbedding.lean`](Papers/arxiv_2403_06604/MarkovianEmbedding.lean) evaluate the rescaled random force at
     `\tilde{t}`, i.e., `\tilde{F}_{\mathrm{R}}(\tilde{t}) = (L / (k_{\mathrm{B}} T)) F_{\mathrm{R}}(\tau_{\mathrm{D}} \tilde{t})`.

## Source & Attribution

- **Title**: *Rapid state-recrossing kinetics in non-Markovian systems*
- **Author(s)**: Qingyuan Zhou, Roland R. Netz, Benjamin A. Dalton
- **Copyright**: Copyright © 2024 Qingyuan Zhou, Roland R. Netz, Benjamin A. Dalton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.06604 (`arXiv:2403.06604v1`); arXiv cond-mat.stat-mech (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all analytical definitions, equations, and mathematical derivations in
`arXiv:2403.06604v1` (`Article.tex`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Physical kernels, potentials, and timescales** ([`Basic.lean`](Papers/arxiv_2403_06604/Basic.lean)):
   - Single-component exponential memory kernel $\Gamma(t) = (\gamma/\tau_\Gamma) e^{-t/\tau_\Gamma}$,
     total friction $\int_0^\infty \Gamma(t)\,dt = \gamma$, and Laplace transform
     $\hat{\Gamma}(s) = \gamma / (1 + s \tau_\Gamma)$.
   - Symmetric bistable quartic potential $U(x) = U_0[(x/L)^2 - 1]^2$, minima at $x = \pm L$,
     barrier height $U(0) = U_0$, barrier curvature $U''(0) = -4 U_0 / L^2$, well curvature
     $U''(\pm L) = 8 U_0 / L^2$, and characteristic timescales $\tau_{\mathrm{m}} = m/\gamma$ and
     $\tau_{\mathrm{D}} = \gamma L^2 / (k_{\mathrm{B}} T)$.
2. **Markovian embedding & dimensionless GLE rescaling** ([`MarkovianEmbedding.lean`](Papers/arxiv_2403_06604/MarkovianEmbedding.lean)):
   - Equivalence of the 1D generalized Langevin equation (Eq. `GLE`) and the 2D Markovian
     embedding system (Eq. `ME`, with the sign repair documented in `## Formalization Notes`) via
     variation of constants and integration by parts.
   - Fluctuation–dissipation covariance identity
     $\langle F_{\mathrm{R}}(t) F_{\mathrm{R}}(t') \rangle = k_{\mathrm{B}} T \Gamma(|t - t'|)$
     for the stationary Ornstein–Uhlenbeck auxiliary coordinate.
   - Dimensionless rescalings of the GLE (Eq. `GLER`), noise autocorrelation (Eq. `(A2)`), and
     Markovian embedding (Eq. `MER`), together with reduction to the 3D first-order system
     with $\tilde{z} = \dot{\tilde{x}}$.
3. **Trajectory crossing times & Appendix B Heaviside mapping** ([`PassageDistributions.lean`](Papers/arxiv_2403_06604/PassageDistributions.lean)):
   - Trajectory crossing-time decomposition (`Fig. 1(b)`): $\tau^{\mathrm{afp}}_{n,1} = \tau^{\mathrm{ffp}}_n$,
     $\tau^{\mathrm{afp}}_{n,i} < \tau^{\mathrm{ffp}}_n$ for $i > 1$,
     $\tau^{\mathrm{tp}}_n \le \tau^{\mathrm{afp}}_{n,i} \le \tau^{\mathrm{ffp}}_n$, and
     $\tau^{\mathrm{tp}}_n = \tau^{\mathrm{ffp}}_n$ if and only if no state-recrossing occurs.
   - Tonelli/Fubini and Heaviside step-function derivation (Appendix B, Eqs. `(B1)`–`(B7)` and
     Eq. `Dist_Rel_main`) of
     $$P_{\mathrm{afp}}(\tau) = \frac{\int_\tau^\infty P_{\mathrm{ffp}}(\tau')\,d\tau'}{\int_0^\infty P_{\mathrm{ffp}}(\tau')\,\tau'\,d\tau'},$$
     unit normalization of $P_{\mathrm{afp}}$, identification on $(0, \infty)$ with
     `MeasureTheory.Measure.integratedTailDensity`, and the second-moment relation
     $\tau_{\mathrm{afp}} = \tau_{\mathrm{ffp}}/2 + \sigma_{\mathrm{ffp}}^2/(2\tau_{\mathrm{ffp}})$.
4. **Multi-exponential series & Grote–Hynes reaction time** ([`ExponentialModes.lean`](Papers/arxiv_2403_06604/ExponentialModes.lean)):
   - Unit normalization, tail-integral transformation (Eq. `Exp_ffp` $\mapsto$ Eq. `Exp_afp`), and
     mean passage times $\tau_{\mathrm{ffp}}$ and $\tau_{\mathrm{afp}}$ for $N$-component
     exponential mixtures.
   - Single-mode Markovian equivalence ($N = 1$: $P_{\mathrm{afp}} = P_{\mathrm{ffp}}$ and
     $\tau_{\mathrm{afp}} = \tau_{\mathrm{ffp}}$) and multi-mode slow-component amplification
     ($N \ge 2$: relative weight amplification factor $\tau^{\mathrm{exp}}_i / \tau^{\mathrm{exp}}_j$
     and strict inequality $\tau_{\mathrm{ffp}} < \tau_{\mathrm{afp}} < \tau^{\mathrm{exp}}_1$).
   - Existence and uniqueness of the positive Grote–Hynes reactive frequency
     $\lambda_{\mathrm{GH}} \in (0, \omega_{\mathrm{b}})$ solving
     $\lambda^2 + \lambda \hat{\Gamma}(\lambda)/m = \omega_{\mathrm{b}}^2$, and the inequality
     $\tau_{\mathrm{TST}} < \tau_{\mathrm{GH}}$.

Numerical simulation histograms and empirical fit values reported in Figures 2–4 (`93%` vs `5%`
histogram bin weights, empirical fit parameters $\tau^{\mathrm{exp}}_1 = 4.1\tau_{\mathrm{D}}$,
$\tau^{\mathrm{exp}}_2 = 0.14\tau_{\mathrm{D}}$, and Monte Carlo trajectory plots) are empirical
numerical observations rather than mathematical theorems and are not part of the formal proofs.

## Module Map

- [`Papers/arxiv-2403.06604.lean`](Papers/arxiv_2403_06604/): Umbrella module importing all components.
- [`Papers/arxiv-2403.06604/Basic.lean`](Papers/arxiv_2403_06604/Basic.lean): Kernels, potentials, timescales, step function, exponential series, and Grote–Hynes definitions.
- [`Papers/arxiv-2403.06604/MarkovianEmbedding.lean`](Papers/arxiv_2403_06604/MarkovianEmbedding.lean): Appendix A Markovian embedding equivalence, FDT covariance, dimensionless rescalings, and Eq. `(A3)` sign counterexample.
- [`Papers/arxiv-2403.06604/PassageDistributions.lean`](Papers/arxiv_2403_06604/PassageDistributions.lean): Trajectory crossing-time identities, Appendix B Heaviside integral mapping, integrated-tail bridge, and moment relations.
- [`Papers/arxiv-2403.06604/ExponentialModes.lean`](Papers/arxiv_2403_06604/ExponentialModes.lean): Multi-exponential series transformation, Markovian limit, mode amplification, and Grote–Hynes root analysis.
- `## Formalization Notes`: Statement discrepancy notes for `arXiv:2403.06604v1`.
