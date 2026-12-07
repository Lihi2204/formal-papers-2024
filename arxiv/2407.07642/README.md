# Machine Learning of Discrete Field Theories with Guaranteed Convergence and Uncertainty Quantification (`arXiv:2407.07642v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christian Offen, *"Machine learning of discrete field theories with guaranteed convergence and uncertainty quantification"* (`arXiv:2407.07642v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2407_07642.lean`](Papers/arxiv_2407_07642/): Root umbrella module exporting the entire formalization under `namespace Papers.arxiv_2407_07642`.
- [`Papers/arxiv_2407_07642/ContinuousLagrangian.lean`](Papers/arxiv_2407_07642/ContinuousLagrangian.lean): Section 1 & Appendix A — first-order field jets, continuous Euler–Lagrange operators (`contELField`, `contELJet`, `contELODE`), total divergences, gauge equivalence vs. alternative Lagrangians, affine linear motions, and the mixed-partial counterexample for Eq. (2) (`Introduction.tex`, line 30).
- [`Papers/arxiv_2407_07642/DiscreteLagrangian.lean`](Papers/arxiv_2407_07642/DiscreteLagrangian.lean): Section 2 — two-point, three-point, and four-point discrete Lagrangian densities, partial gradients, discrete Euler–Lagrange operators (`delTemporal`, `del3Pt`, `del4Pt`), discrete conjugate momenta (`Mm⁺`, `Mm⁻`), discrete action stationarity on periodic meshes, temporal reduction $L_{d,\Delta x}$, gauge equivalence, discrete divergences, and gauge normalisation (Proposition 1).
- [`Papers/arxiv_2407_07642/C1ClosureSpace.lean`](Papers/arxiv_2407_07642/C1ClosureSpace.lean): Functional-analytic foundations for Section 5 — the Banach space $\mathcal{C}^1(\overline{\Omega}, \mathbb{R})$ (`C1ClosureSpace Ω`), completeness on open domains, bounded linear evaluation/pullback operators, uniform-convergence characterization, and strong convergence of nested minimum-norm elements in uniformly convex Banach spaces (`tendsto_minNormElem_of_antitone`).
- [`Papers/arxiv_2407_07642/GaussianProcessRKHS.lean`](Papers/arxiv_2407_07642/GaussianProcessRKHS.lean): Reproducing kernel Hilbert spaces and Gaussian process conditioning — Riesz covariance operator $\mathcal{K}$, kernel realization, canonical Gaussian processes $\xi \sim \mathcal{N}(0, \mathcal{K})$ (`canonicalGPLaw`, `IsCanonicalGaussianProcess`), Gram matrix $\Theta$, posterior mean and covariance operator, minimum-norm optimal recovery, and conditional expectation identities (`condExp_eval_eq_apply_minNormInterpolant`, `condExp_eval_eq_apply_posteriorMean`).
- [`Papers/arxiv_2407_07642/DataDrivenFramework.lean`](Papers/arxiv_2407_07642/DataDrivenFramework.lean): Section 3 (§3.1–§3.2) & Section 4 uncertainty quantification — continuous linear $\mathcal{C}^1(\overline{\Omega})$ operators (`c1Del3PtCLM`, `c1Del4PtCLM`, `c1MmMinus*`, `c1MmPlus*`, `c1Ev*`), bundled observation operators $\Phi_b^M$, 9-block Gram matrices $\Theta$, posterior mean Lagrangians, posterior covariance operators, convex optimal recovery, posterior `DEL` uncertainty, zero uncertainty on training stencils, and a concrete quadratic RKHS witness (`QuadRKHS3Pt`).
- [`Papers/arxiv_2407_07642/FieldTheoryExamples.lean`](Papers/arxiv_2407_07642/FieldTheoryExamples.lean): Section 4 (§4.1–§4.2) & Section 5 (remark on $\hat{\Omega}_{\mathrm{pre}}$) — discrete wave equation and its temporal reduction, five-point stencil degeneracy, discrete travelling-wave dispersion relation (`travellingWave_line83_counterexample`), discrete nonlinear Schrödinger equation (`experiment_SE_line34_counterexample`, `experiment_SE_line29_counterexample`), and real-complex Schrödinger equivalence.
- [`Papers/arxiv_2407_07642/ConvergenceAnalysis.lean`](Papers/arxiv_2407_07642/ConvergenceAnalysis.lean): Section 5 — admissible stencil sets $\hat{\Omega}_{\mathrm{pre}}$, single-point normalisation $\Phi_b$, nested affine constraint spaces $A^{(j)}$ and $A^{(\infty)}$, strong convergence in $\|\cdot\|_B$ and $\|\cdot\|_{\mathcal{C}^1(\overline{\Omega})}$ (Proposition 2), posterior Gaussian process convergence (Theorem 1), dense-projection coverage remark, and joint non-vacuity witness on `QuadRKHS3Pt`.
- [`Papers/arxiv_2407_07642/TemporalConvergence.lean`](Papers/arxiv_2407_07642/TemporalConvergence.lean): Appendix B — temporal discrete Lagrangian convergence (Theorem 2) with normalisation $\Phi_b(L_d) = (-\nabla_2 L_d(u_b), L_d(u_b))$, Lipschitz discrete flow map deduction, and concrete quadratic temporal RKHS witness.
- [Formalization Notes](#formalization-notes): Verified formalization notes with compiling counterexamples and amended statements.

## Scope

- Every theorem, proposition, lemma, and counterexample in `Papers/arxiv_2407_07642/` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `sorry` or custom axioms.
- All analytical derivations, variational equations, Gaussian process conditioning identities, and convergence theorems in Sections 1–5 and Appendices A–B are formalized; empirical numerical PDE simulations and plots in Section 4 (`Experiment_DiscreteWave.tex` and `Experiment_SE.tex`) are outside the scope of formal mathematical theorems.

## Formalization Notes

The notes below record discrepancies identified in the compiled LaTeX source of Christian Offen, *"Machine learning of discrete field theories with guaranteed convergence and uncertainty quantification"* (`arXiv:2407.07642v1`), together with compiling counterexamples and amended statements in `Papers/arxiv_2407_07642/`.

---

### 1. Missing Mixed-Partial Term in Continuous Field Euler–Lagrange Equation (Eq. (2), `Introduction.tex`, line 30)

- **Compiled source statement**: In Section 1 (`Introduction.tex`, lines 28–31, Eq. (2)), the expanded second-order Euler–Lagrange expression for a first-order autonomous Lagrangian $L(u, u_{t_1}, \ldots, u_{t_n})$ is printed as
  $$\mathrm{EL}(L)(u) = \sum_{k,l=1}^n \frac{\partial^2 L}{\partial u_{t_k}\partial u_{t_l}} u_{t_k, t_l} - \frac{\partial L}{\partial u}.$$
- **Note**: Expanding $\sum_{k=1}^n \frac{\partial}{\partial t_k}\!\left(\frac{\partial L}{\partial u_{t_k}}(u(t), \nabla u(t))\right) - \frac{\partial L}{\partial u}$ by the chain rule also produces the mixed partial derivative term $+\sum_{k=1}^n \frac{\partial^2 L}{\partial u_{t_k}\partial u} u_{t_k}$, which is included in Appendix A (`Appendix.tex`, line 15) but omitted in Eq. (2) (`Introduction.tex`, line 30).
- **Counterexample and repair (`ContinuousLagrangian.lean`)**:
  - For $n = 1, d = 1$, $L(u, u_t) = u \cdot u_t$, and $u(t) = t$, the true Euler–Lagrange operator vanishes identically ($\mathrm{EL}(L)(u)(t) = 0$), whereas the truncated expression evaluates to $-1 \neq 0$ (`Papers.arxiv_2407_07642.eqELContinuousTruncated_ne_contELField`).
  - The full identity including the mixed partial sum is proved in `Papers.arxiv_2407_07642.contELField_eq_eqELContinuousTruncated_add_mixed` and `Papers.arxiv_2407_07642.contELField_apply_eq_contELJet`.

---

### 2. Dimension of the Covariance Matrix $\Theta$ (Section 3.2, `ml_method.tex`, line 75)

- **Compiled source statement**: Section 3.2 (`ml_method.tex`, line 75) writes $\Theta \in \mathbb{R}^{(M+1)d \times (M+1)d}$ for the covariance matrix of the bundled observation operator $\Phi_b^M$.
- **Note**: In its definition in Section 3.2, $\Phi_b^M$ maps into $(\mathbb{R}^d)^M \times \mathbb{R}^d \times \mathbb{R} \cong \mathbb{R}^{(M+1)d + 1}$: it combines $M$ discrete Euler–Lagrange constraints in $\mathbb{R}^d$, one conjugate-momentum constraint $\mathrm{Mm}^-(L_d)(\mathfrak{u}_b) = p_b \in \mathbb{R}^d$, and one scalar value constraint $L_d(u_b) = c_b \in \mathbb{R}$. Accordingly, the displayed block matrix $\Theta$ has $M + 2$ block rows/columns of total size $((M + 1)d + 1) \times ((M + 1)d + 1)$. Omitting the final scalar row/column leaves constant shifts $L_d \mapsto L_d + c$ unconstrained.
- **Counterexample and repair (`DataDrivenFramework.lean`)**:
  - `Papers.arxiv_2407_07642.theta_dim_ne_without_ev_row` proves `(M + 1) * d ≠ (M + 1) * d + 1`, and `Papers.arxiv_2407_07642.const_shift_undetected_without_ev` exhibits two distinct discrete Lagrangians differing by a nonzero constant shift that agree on all $\mathrm{DEL}$ and $\mathrm{Mm}^-$ rows.
  - The full $((M + 1)d + 1) \times ((M + 1)d + 1)$ Gram matrix and its 9-block structure are formalized via `Papers.arxiv_2407_07642.obsIndexEquiv`, `Papers.arxiv_2407_07642.thetaMatrix3Pt`, and `Papers.arxiv_2407_07642.thetaMatrix4Pt`.

---

### 3. Wavenumber Factor in the Discrete Travelling-Wave Dispersion Relation (Section 4.1, `Experiment_DiscreteWave.tex`, line 83)

- **Compiled source statement**: For the travelling wave $u_{\mathrm{TW}}(t, x) = a_1 \sin(\kappa (x - c t)) + a_2 \cos(\kappa (x - c t))$ with spatial wavenumber $\kappa = 2\pi k$ ($k \in \mathbb{Z}$), Section 4.1 (`Experiment_DiscreteWave.tex`, line 83) writes the discrete wave dispersion relation as
  $$\cos(\kappa c \Delta t) = 1 - \frac{\Delta t^2}{2} + \frac{\Delta t^2}{\Delta x^2}\bigl(\cos(k \Delta x) - 1\bigr).$$
- **Note**: Because the spatial argument is $\kappa x = 2\pi k x$, shifting $x \mapsto x \pm \Delta x$ shifts the phase by $\kappa \Delta x$, so the dispersion relation must use $\cos(\kappa \Delta x)$ rather than $\cos(k \Delta x)$:
  $$\cos(\kappa c \Delta t) = 1 - \frac{\Delta t^2}{2} + \frac{\Delta t^2}{\Delta x^2}\bigl(\cos(\kappa \Delta x) - 1\bigr).$$
- **Counterexample and repair (`FieldTheoryExamples.lean`)**:
  - For $\Delta t = 1/40$, $\Delta x = 1/20$, and $k = 1$ ($\kappa = 2\pi$), `Papers.arxiv_2407_07642.travellingWave_line83_counterexample` constructs a real wave speed $c$ solving the printed relation with $\cos(k \Delta x)$ whose travelling wave fails the discrete wave equation at $(0, 0)$.
  - The exact necessary and sufficient dispersion relation with $\cos(\kappa \Delta x)$ is proved in `Papers.arxiv_2407_07642.discreteWaveStencilResidual_travellingWave_iff`.

---

### 4. Index Permutation in $u_{\Delta t,\mathrm{cntr}}$ (Section 4.2, `Experiment_SE.tex`, line 34)

- **Compiled source statement**: Section 4.2 (`Experiment_SE.tex`, line 34) writes
  $$u_{\Delta t,\mathrm{cntr}} = \frac{1}{8\Delta t}\bigl((u^+_+ - u^+_-) + 2(u_+ - u_-) + (u^-_+ - u^-_-)\bigr).$$
- **Note**: In the paper's stencil notation, superscripts $\pm$ denote temporal shifts ($t \pm \Delta t$) and subscripts $\pm$ denote spatial shifts ($x \pm \Delta x$). The parenthesized pairs on line 34 take spatial differences ($u^+_+ - u^+_-$, etc.) divided by $\Delta t$, whereas the cell-averaged temporal derivative $(u_{\Delta t})_{\mathrm{cntr}}$ entering $\mathrm{DEL}(L_d^{\mathrm{ref}})$ in the discrete Schrödinger Euler–Lagrange equation (`Experiment_SE.tex`, line 29) is
  $$(u_{\Delta t})_{\mathrm{cntr}} = \frac{1}{8\Delta t}\bigl((u^+_+ - u^-_+) + 2(u^+ - u^-) + (u^+_- - u^-_-)\bigr).$$
- **Counterexample and repair (`FieldTheoryExamples.lean`)**:
  - With $V = \mathrm{id}$, $\Delta t = 7/400$, and $\Delta x = 1/10$, `Papers.arxiv_2407_07642.experiment_SE_line34_counterexample` constructs a nine-point stencil solving $\mathrm{DEL}(L_d^{\mathrm{ref}})(\mathfrak{u}) = 0$ for which the printed expression on line 34 disagrees with $(u_{\Delta t})_{\mathrm{cntr}}$ and fails the discrete Schrödinger Euler–Lagrange equation.
  - The exact cell-average identity is proved in `Papers.arxiv_2407_07642.seStencilShiftAvg_seCellDt` and `Papers.arxiv_2407_07642.del4Pt_discreteSchrodingerLagrangian_eq_zero_iff`.

---

### 5. Signs in the Expanded Discrete Schrödinger Equation (Section 4.2, `Experiment_SE.tex`, line 29)

- **Compiled source statement**: In Section 4.2 (`Experiment_SE.tex`, lines 28–29), the discrete Schrödinger Euler–Lagrange equation is written as
  $$0 = \mathrm{DEL}(L_d^{\mathrm{ref}}) = 2 J u_{\Delta t,\mathrm{cntr}} + 2 u_{\Delta x^2} - 2\bigl(V'(\|u_{\mathrm{cntr}}\|^2) u_{\mathrm{cntr}}\bigr)_{\mathrm{cntr}} \iff J u_{\Delta t,\mathrm{cntr}} = u_{\Delta x^2} - \bigl(V'(\|u_{\mathrm{cntr}}\|^2) u_{\mathrm{cntr}}\bigr)_{\mathrm{cntr}}.$$
- **Note**: Dividing $0 = 2 J u_{\Delta t,\mathrm{cntr}} + 2 u_{\Delta x^2} - 2(V'(\|u_{\mathrm{cntr}}\|^2) u_{\mathrm{cntr}})_{\mathrm{cntr}}$ by $2$ and isolating $J u_{\Delta t,\mathrm{cntr}}$ gives
  $$J u_{\Delta t,\mathrm{cntr}} = -u_{\Delta x^2} + \bigl(V'(\|u_{\mathrm{cntr}}\|^2) u_{\mathrm{cntr}}\bigr)_{\mathrm{cntr}},$$
  matching the continuum real Schrödinger equation in Section 4.2 (`Experiment_SE.tex`, line 52); line 29 reverses the signs on the right-hand side.
- **Counterexample and repair (`FieldTheoryExamples.lean`)**:
  - With $V = \mathrm{id}$, $\Delta t = 7/400$, and $\Delta x = 1/10$, `Papers.arxiv_2407_07642.experiment_SE_line29_counterexample` constructs a nine-point stencil solving $\mathrm{DEL}(L_d^{\mathrm{ref}})(\mathfrak{u}) = 0$ that violates the sign-reversed right-hand side on line 29.
  - The corrected equivalence is proved in `Papers.arxiv_2407_07642.del4Pt_discreteSchrodingerLagrangian_eq_zero_iff`.

## Source & Attribution

- **Title**: *Machine learning of discrete field theories with guaranteed convergence and uncertainty quantification*
- **Author(s)**: Christian Offen
- **Copyright**: Copyright © 2024 Christian Offen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07642 (`arXiv:2407.07642v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
