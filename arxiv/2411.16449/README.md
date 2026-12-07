# Alpha-Delta Transitions in Cortical Rhythms as grazing bifurcations (`arXiv:2411.16449`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of the singular-perturbation, equilibrium,
stability, Filippov piecewise-smooth geometry, and grazing-bifurcation analysis of the single-column
Jansen–Rit neural mass model in `arXiv:2411.16449`.

## Formalization Notes

The items below record discrepancies between formulas or numerical labels printed in the compiled
source `main.tex` (`arXiv:2411.16449`, v1) and their underlying
mathematical definitions, together with the formal counterexamples and repairs verified in Lean 4
under standard Lean axioms.

1. **Threshold slope of the dimensional sigmoid (Section 2, text after Eq. (2) and Table 1)**:
   - *Source text*: `main.tex` defines $\mathrm{Sigm}(Y) = \frac{2e_0}{1 + \mathrm{e}^{r(y_0 - Y)}}$ (Eq. (2)) and states in the following paragraph and in Table 1 that $r$ is the slope $\mathrm{Sigm}'(y_0)$ of $\mathrm{Sigm}$ at $y = y_0$.
   - *Correction & formal verification*: Differentiating Eq. (2) yields $\mathrm{Sigm}'(y_0) = e_0 r / 2$ (`Papers.arxiv_2411_16449.deriv_sigm_at_threshold`). At the baseline parameter values $2e_0 = 5\,\mathrm{s}^{-1}$ and $r = 0.56\,\mathrm{mV}^{-1}$ (`jansenRitBaseline`), $\mathrm{Sigm}'(y_0) = 0.7 \neq 0.56 = r$ (`Papers.arxiv_2411_16449.sigm_baseline_deriv_counterexample`). By contrast, the rescaled dimensionless sigmoid $S_\epsilon(y) = (1 + \exp(-y/\epsilon))^{-1}$ in Section 3.1 correctly has slope $S_\epsilon'(0) = 1/(4\epsilon)$ (`deriv_dimlessSigm_zero`).

2. **Sign of $y_3 - y_2$ in the codimension-2 tangency set $D_1'$ (Section 3.4, "Periodic orbits in the small-$\epsilon$ limit")**:
   - *Source text*: Following the definition $D_1 = \{y : y_3 - y_2 = y_{0,1}\}$, `main.tex` writes the associated codimension-2 tangency set as $D_1' = \{(y, \dot y) : y_2 - y_3 = y_{0,1},\ \dot y_2 = \dot y_3\}$, reversing the sign of $y_3 - y_2$.
   - *Correction & formal verification*: Whenever $y_{0,1} > 0$, the set $\{y_2 - y_3 = y_{0,1}\}$ is disjoint from $D_1 = \{y_3 - y_2 = y_{0,1}\}$ (`Papers.arxiv_2411_16449.disjoint_paperTangentPlane1Erratum_discontPlane1`). The exact Filippov tangency set on $D_1$ is $D_1' = \{(y, \dot y) : y_3 - y_2 = y_{0,1},\ \dot y_2 = \dot y_3\}$ (`filippovTangentSet_discontPlane1_eq`), witnessed by the point $(0, 0, y_{0,1}, 0, 0, 0) \in D_1'$ (`erratum_paperTangentPlane1_counterexample`).

3. **Swapped vector-field weights in the general Filippov sliding formula (Section 3.4, "Periodic orbits in the small-$\epsilon$ limit")**:
   - *Source text*: In the introductory review of Filippov sliding on $\{h(x) = 0\}$, `main.tex` prints
     $$\dot x(t) = \frac{f_+(x)\, h'(x) f_+(x) - f_-(x)\, h'(x) f_-(x)}{h'(x) f_+(x) - h'(x) f_-(x)},$$
     where $f_+(x)$ and $f_-(x)$ in the numerator are not exchanged.
   - *Correction & formal verification*: Applying $h'(x)$ to the printed expression yields $h'(x) f_+(x) + h'(x) f_-(x)$, which fails the tangency condition $h'(x)\dot x = 0$ whenever $h'(x) f_+(x) + h'(x) f_-(x) \neq 0$. The true Filippov sliding vector field (`ODE.filippovSlidingVec`) is $\frac{f_-(x)\, h'(x) f_+(x) - f_+(x)\, h'(x) f_-(x)}{h'(x) f_+(x) - h'(x) f_-(x)}$, contrasted on $h(x_1, x_2) = x_1$, $f_+(x) = (-1, 0)$, $f_-(x) = (2, 0)$ in `Papers.arxiv_2411_16449.erratum_paperSlidingVec_counterexample`.

4. **Representative $(b^*, G)$ coordinates in Section 3.4 prose vs. Figure 5 caption (Section 3.4, Figure 5)**:
   - *Source text*: The prose describing Figure 5(b,c) writes $(b^*, G) = (0.4, 0.14)$ for the alpha-regime point and $(0.4, 0.16)$ for the delta-regime point, whereas the Figure 5 caption gives $(b^*, G) = (0.4, 1.4)$ and $(0.4, 1.6)$.
   - *Correction & formal verification*: At $b^* = 0.4$, $\alpha_2 = 0.8$, $\alpha_4 = 0.25$, and $y_{0,1} \le 0.1$, the singular-limit Hopf threshold $G_1 = \alpha_2 b^* / (\alpha_4 + y_{0,1} b^* / 2)$ exceeds $32/27 > 1.18$, so $G = 0.14$ and $G = 0.16$ lie in the pre-Hopf steady-state regime $I_1 = (0, G_1)$ rather than the oscillatory regime (`Papers.arxiv_2411_16449.erratum_fig5_parameter_regime_counterexample`).

## Source & Attribution

- **Title**: *Alpha-Delta Transitions in Cortical Rhythms as grazing bifurcations*
- **Author(s)**: Huda Mahdi, Jan Sieber, Krasimira Tsaneva-Atanasova
- **Copyright**: Copyright © 2024 Huda Mahdi, Jan Sieber, Krasimira Tsaneva-Atanasova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.16449 (`arXiv:2411.16449v2`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (Apache-2.0) (https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2411_16449/` are proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

- **Formalized mathematical content**:
  1. Dimensional single-column Jansen–Rit ODE system, sigmoidal firing-rate activation, and baseline parameter configuration (Section 2).
  2. Non-dimensionalisation, exact chain-rule ODE solution equivalence, and singular convergence of rescaled sigmoids to Heaviside switches as $\epsilon \to 0^+$ (Sections 3.1–3.2).
  3. Critical bifurcation thresholds $G_1, G_2, G_3, G_4$, piecewise-constant Heaviside equilibrium equation $\mathrm{Rhs}_0(y_1)$, complete classification of equilibria and Filippov pseudo-equilibria across intervals $I_1, I_2, I_3, I_4$ (Table 3), Intermediate Value Theorem persistence of smooth finite-$\epsilon$ equilibrium branches, and positive lower bounds for $O(\epsilon)$ excitatory thresholds (Section 3.3).
  4. Exact $6 \times 6$ Jacobian, closed-form characteristic polynomial, Index `0` Hurwitz and Poincaré–Lyapunov local exponential stability, decoupled and coupled eigenvalue-index counts for Index `1` and Index `2` pseudo-equilibria via root continuity, Hopf boundary imaginary eigenvalue pair $\lambda = \pm i\sqrt{b^*}$, and finite-$\epsilon$ Table 3 indices along smooth equilibrium families (Section 3.3, Table 3).
  5. Filippov switching hyperplanes $D_1, D_2, D_3$, inertial normal continuity ruling out codimension-$1$ sliding, codimension-$2$ tangency sets $D_1', D_2', D_3'$, and invariant reduction to the four-dimensional negative-feedback subsystem (Section 3.4).
  6. Critically damped matrix-exponential propagator $Y_{\mathrm{adv}}$, periodic boundary operator $Y_{\mathrm{per}}$, four-equation algebraic crossing system, global $C^1$ periodic orbit gluing, and quadratic tangency with $D_3$ at the grazing bifurcation (Section 3.4).
- **Scope boundary**: Numerical continuation curves generated by external software (`COCO`, `XPPAUT`, `MATLAB` `ode45` in Figures 1, 3h, 4a, 5, and 6) and the open problems posed in Section 4 (asymptotic threshold scaling for SNIC onset, singular Hopf canard explosion, and finite-slope inhibitory sigmoid ODEs) are descriptive/numerical or explicitly left open in the source paper.

## Module Map

| Module | Source section | Summary of formalized results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2411_16449.lean`](Papers/arxiv_2411_16449/) | All | Root module exporting the formalization |
| [`JansenRit.lean`](Papers/arxiv_2411_16449/JansenRit.lean) | Section 2 | Dimensional ODE system, `sigm` properties, `jansenRitBaseline`, threshold slope check |
| [`Nondimensional.lean`](Papers/arxiv_2411_16449/Nondimensional.lean) | Sections 3.1–3.2 | Dimensionless rescaling, `isNondimSolution_iff_isDimensionalSolution`, Heaviside limit |
| [`Equilibria.lean`](Papers/arxiv_2411_16449/Equilibria.lean) | Section 3.3 | Critical thresholds $G_1$–$G_4$, `rhs0`, and complete Table 3 classification across $I_1$–$I_4$ |
| [`EquilibriumBranches.lean`](Papers/arxiv_2411_16449/EquilibriumBranches.lean) | Section 3.3 | IVT persistence of finite-$\epsilon$ equilibrium branches and $O(\epsilon)$ threshold bounds |
| [`Stability.lean`](Papers/arxiv_2411_16449/Stability.lean) | Section 3.3 (Table 3) | $6 \times 6$ Jacobian, characteristic polynomial, Index `0` stability, decoupled limits, Hopf pair |
| [`EigenvalueIndices.lean`](Papers/arxiv_2411_16449/EigenvalueIndices.lean) | Section 3.3 (Table 3) | Half-plane root-count homotopy invariance, perturbed Index `1`/`2`, finite-$\epsilon$ Table 3 indices |
| [`PiecewiseSmoothGeometry.lean`](Papers/arxiv_2411_16449/PiecewiseSmoothGeometry.lean) | Section 3.4 | Filippov hyperplanes $D_1$–$D_3$, absence of sliding, tangency sets $D_1'$–$D_3'$, 4D reduction |
| [`AlphaPeriodicOrbits.lean`](Papers/arxiv_2411_16449/AlphaPeriodicOrbits.lean) | Section 3.4 | Propagator $Y_{\mathrm{adv}}$, operator $Y_{\mathrm{per}}$, crossing equations, $C^1$ gluing, grazing tangency |
