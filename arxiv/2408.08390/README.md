# An Implicit Function Method for Computing the Stability Boundaries of Hill's Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory, stability criteria, sensitivity differential
equations, and Arnold tongue boundary equations in Karthik Chikmagalur and Bassam Bamieh, *"An
Implicit Function Method for Computing the Stability Boundaries of Hill's Equation"*
(`arXiv:2408.08390v1`).

## Formalization Notes

The notes below record three formula discrepancies encountered while formalizing Karthik Chikmagalur and
Bassam Bamieh, *"An Implicit Function Method for Computing the Stability Boundaries of Hill's
Equation"*, `arXiv:2408.08390v1` (`stability_plot_method.tex`). Each
item cites the compiled LaTeX location in `arXiv:2408.08390v1`, explains the mathematical
discrepancy, points to a machine-checked counterexample satisfying all standing assumptions of the
paper, and points to the amended statement proved in Lean (all declarations live in
`namespace Papers.arxiv_2408_08390`).

---

### 1. Section 3.1, line 148: Stability inequality written as boundary equality $\mathrm{Tr}\{\Theta(2\pi, 0)\} = \pm 2$

- **Compiled source location (`arXiv:2408.08390v1`)**: Section 3.1,
  `stability_plot_method.tex`, line 148:
  > *"Together, the conditions $\det \Theta(t,0) = 1$, $\bar{\sigma}(\Theta(2\pi,0)) \le 1$ and the
  > fact That $\Theta(2\pi,0)$ is real and $2 \times 2$ imply that system (3.1) is stable iff
  > $\mathrm{Tr}\{\Theta(2\pi,0)\} = \pm 2$."*
- **Mathematical note**: For a real $2 \times 2$ matrix $M$ with $\det M = 1$, the characteristic
  polynomial over $\mathbb{C}$ is $\lambda^2 - \mathrm{Tr}(M)\lambda + 1$. Its complex roots have
  modulus at most $1$ (i.e., spectral radius $\rho(M) \le 1$, matching the stability definition on
  line 138) if and only if $|\mathrm{Tr}(M)| \le 2$. The equality
  $\mathrm{Tr}\{\Theta(2\pi, 0)\} = \pm 2$ characterizes the *stability boundary* (as stated two
  lines later on line 150 and in the Figure 3.1 caption on line 175), whereas the interior
  $|\mathrm{Tr}\{\Theta(2\pi, 0)\}| < 2$ consists of elliptically stable parameters where all
  solutions are uniformly bounded on $\mathbb{R}$.
- **Counterexample under standing assumptions**: `Papers.arxiv_2408_08390.exists_pos_eps_cos_stable_trace_ne_pm_two`
  (`Papers/arxiv_2408_08390/HillSensitivity.lean`) exhibits the smooth, $2\pi$-periodic, zero-mean
  forcing $p(t) = \cos t$ at positive spring constant $a = 1/16 > 0$ and positive forcing amplitude
  $\epsilon > 0$, proving that $\rho(\Theta(2\pi, 0; 1/16, \epsilon)) \le 1$ and every global
  trajectory of Hill's equation is uniformly bounded on $\mathbb{R}$, while
  $\mathrm{Tr}\{\Theta(2\pi, 0; 1/16, \epsilon)\} \ne 2$ and
  $\mathrm{Tr}\{\Theta(2\pi, 0; 1/16, \epsilon)\} \ne -2$.
- **Formalized statement**: `Papers.arxiv_2408_08390.spectralRadius_hillMonodromy_le_one_iff`
  (`Papers/arxiv_2408_08390/HillSpectrum.lean`) proves
  `spectralRadius ℂ ((hillMonodromy p a ε).map (algebraMap ℝ ℂ)) ≤ 1 ↔ |(hillMonodromy p a ε).trace| ≤ 2`
  for every continuous forcing $p$ and all $(a, \epsilon) \in \mathbb{R}^2$, complemented by uniform
  trajectory boundedness for $|\mathrm{Tr}\{\Theta(2\pi, 0)\}| < 2$ in
  `Papers.arxiv_2408_08390.exists_pos_forall_norm_le_of_abs_trace_lt_two`.

---

### 2. Section 3.3, line 283: Omitted trace operator $\mathrm{Tr}$ in the damped tongue-tip condition

- **Compiled source location (`arXiv:2408.08390v1`)**: Section 3.3, `stability_plot_method.tex`, line 283:
  > *"We find these initial conditions $(\epsilon_0, a_0)$ numerically, using the criteria
  > $|\mathrm{Tr}[\Phi(2\pi, 0; a_0, \epsilon_0)]| = 2\cosh(2\pi\kappa)$ and
  > $\left.\frac{\partial}{\partial a}[\Phi(2\pi, 0; a, \epsilon)]\right|_{(\epsilon_0, a_0)} = 0$."*
- **Mathematical note**: In the second equation on line 283, the trace operator $\mathrm{Tr}$ is
  omitted before $\Phi(2\pi, 0; a, \epsilon)$ (compare the Figure 3.5 caption on line 288 and
  Section 4 on line 306, which both write the scalar derivative
  $\left.\frac{\partial}{\partial a}\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon)]\right|_{(\epsilon_0, a_0)} = 0$).
  At the left-most point of a damped Arnold tongue where $\epsilon(a)$ attains a local minimum along
  the contour $\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon)] = \pm 2\cosh(2\pi\kappa)$, the scalar partial
  derivative $\frac{\partial}{\partial a}\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon)]$ vanishes, whereas
  the full $2 \times 2$ matrix derivative $\frac{\partial}{\partial a}\Phi(2\pi, 0; a, \epsilon)$
  never vanishes at any parameter triple $(a, \epsilon, \kappa) \in \mathbb{R}^3$. Indeed, pulling
  back by $\Phi(0, 2\pi)$ via Duhamel's formula gives the $(1, 0)$ entry of
  $\Phi(0, 2\pi)\,\partial_a \Phi(2\pi, 0)$ as $-\int_0^{2\pi} \Phi_{00}(s, 0)^2\,\mathrm{d}s < 0$
  since $\Phi_{00}(0, 0) = 1$.
- **Counterexample under standing assumptions**: `Papers.arxiv_2408_08390.hillSensitivityA_two_pi_ne_zero`
  (`Papers/arxiv_2408_08390/HillSensitivity.lean`) and
  `Papers.arxiv_2408_08390.deriv_transformedHillMonodromy_a_ne_zero`
  (`Papers/arxiv_2408_08390/DampedBoundaries.lean`) prove that for every continuous forcing $p$ (in
  particular $p(t) = \cos t$) and all $a, \epsilon, \kappa \in \mathbb{R}$ (including $a > 0$,
  $\epsilon > 0$, $\kappa > 0$), the matrix derivative
  `deriv (fun a ↦ transformedHillMonodromy p a ε κ) a₀` is strictly nonzero.
- **Formalized statement**: `Papers.arxiv_2408_08390.trace_hillSensitivityA_transformed_eq_zero_of_isLocalExtr`
  (`Papers/arxiv_2408_08390/DampedBoundaries.lean`) proves that at any local extremum $a_0$ of a
  differentiable contour curve $a \mapsto \epsilon(a)$ on
  $\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon(a), \kappa)] = c$, the scalar trace derivative vanishes:
  `(hillSensitivityA p (2 * Real.pi) (a₀ - κ ^ 2) (ε a₀)).trace = 0`.

---

### 3. Appendix A, Table A.1, line 380: Damped monodromy trace threshold $|\mathrm{Tr}[\Theta(2\pi, 0)]| \le 2$ vs. $1 + e^{-4\pi\kappa}$

- **Compiled source location (`arXiv:2408.08390v1`)**: Appendix A,
  Table A.1, `stability_plot_method.tex`,
  lines 372–383:
  > Caption: *"A summary of the stability criterion for the damped Hill's equation (3.9) in its
  > original and transformed (A.3) form. Both criteria involve the traces of the monodromy maps of
  > the systems, and the stability boundary corresponds to different contours. The two forms are
  > equivalent."*
  > Row `Stability criterion`: Damped column lists $|\mathrm{Tr}[\Theta(2\pi, 0)]| \le 2$;
  > Transformed (undamped) column lists $|\mathrm{Tr}[\Phi(2\pi, 0)]| \le 2\cosh(2\pi\kappa)$.
- **Mathematical note**: By equation (A.5),
  $\Phi(2\pi, 0) = e^{2\pi\kappa} K \Theta(2\pi, 0) K^{-1}$, so
  $\mathrm{Tr}[\Phi(2\pi, 0)] = e^{2\pi\kappa}\mathrm{Tr}[\Theta(2\pi, 0)]$ while
  $\det \Theta(2\pi, 0) = e^{-4\pi\kappa}$. Dividing the transformed criterion
  $|\mathrm{Tr}[\Phi(2\pi, 0)]| \le 2\cosh(2\pi\kappa) = e^{2\pi\kappa} + e^{-2\pi\kappa}$ by
  $e^{2\pi\kappa} > 0$ yields the equivalent damped-monodromy criterion
  $$|\mathrm{Tr}[\Theta(2\pi, 0)]| \le 2 e^{-2\pi\kappa}\cosh(2\pi\kappa) = 1 + e^{-4\pi\kappa}.$$
  This agrees with $2$ only in the undamped case $\kappa = 0$; for every $\kappa > 0$, one has
  $1 + e^{-4\pi\kappa} < 2$, so parameters with
  $1 + e^{-4\pi\kappa} < |\mathrm{Tr}[\Theta(2\pi, 0)]| < 2$ satisfy the left-hand Table A.1 bound
  $|\mathrm{Tr}[\Theta(2\pi, 0)]| \le 2$ yet have $|\mathrm{Tr}[\Phi(2\pi, 0)]| > 2\cosh(2\pi\kappa)$
  and an eigenvalue of $\Theta(2\pi, 0)$ outside the unit circle.
- **Counterexample under standing assumptions**: `Papers.arxiv_2408_08390.exists_pos_cos_damped_table1_discrepancy`
  (`Papers/arxiv_2408_08390.lean`, combining primary Mathieu tongue instability from
  `ArnoldTongues.lean` with `Papers.arxiv_2408_08390.exists_pos_kappa_table1_discrepancy_of_two_lt_abs_trace`
  in `DampedBoundaries.lean`) exhibits $p(t) = \cos t$ (smooth, $2\pi$-periodic, zero mean) together
  with $a > 0$, $\epsilon > 0$, and $\kappa > 0$ such that
  $|\mathrm{Tr}[\Theta(2\pi, 0; a, \epsilon, \kappa)]| < 2$, yet
  $|\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon, \kappa)]| > 2\cosh(2\pi\kappa)$, the complex spectral
  radius of $\Theta(2\pi, 0; a, \epsilon, \kappa)$ is strictly greater than $1$, and the damped
  Hill equation admits an unbounded global solution on $[0, \infty)$.
- **Formalized statement**: `Papers.arxiv_2408_08390.abs_trace_transformedHillMonodromy_le_iff_damped`
  and `Papers.arxiv_2408_08390.spectralRadius_dampedHillMonodromy_le_one_iff_damped_trace`
  (`Papers/arxiv_2408_08390/DampedStability.lean`) prove that for every continuous forcing $p$, all
  $a, \epsilon \in \mathbb{R}$, and all $\kappa \ge 0$,
  $$|\mathrm{Tr}[\Phi(2\pi, 0)]| \le 2\cosh(2\pi\kappa)
    \iff |\mathrm{Tr}[\Theta(2\pi, 0)]| \le 1 + e^{-4\pi\kappa}
    \iff \rho(\Theta(2\pi, 0)) \le 1.$$

## Source & Attribution

- **Title**: *An Implicit Function Method for Computing the Stability Boundaries of Hill's Equation*
- **Authors**: Karthik Chikmagalur and Bassam Bamieh (Department of Mechanical Engineering,
  University of California, Santa Barbara)
- **Copyright**: Copyright © 2024 Karthik Chikmagalur and Bassam Bamieh, retained under the source
  license below.
- **Source**: https://arxiv.org/abs/2408.08390 (formalized version: `arXiv:2408.08390v1`, dated
  2024-08-15)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)
  - Canonical deed: https://creativecommons.org/licenses/by/4.0/
  - Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original source paper is provided "as-is" without warranties or
  representations of any kind, as described in Section 5 of `CC BY 4.0`
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2408_08390.lean` and
  `Papers/arxiv_2408_08390/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from `arXiv:2408.08390v1`, translating the paper's mathematical
  definitions, statements, and proofs into machine-checked Lean 4 code and recording minor formula
  repairs in `## Formalization Notes`. No endorsement by, or affiliation with, the original authors or copyright
  holders is implied.

## Scope & Foundations

- **Axiomatic foundation**: Proved in Lean using standard Lean axioms (`propext`,
  `Classical.choice`, and `Quot.sound`), with zero `sorry`s and zero external axioms or
  conjecture hypotheses. All declarations are organized inside `namespace Papers.arxiv_2408_08390`.
- **Mathematical coverage**: Every analytical definition, differential equation, lemma, theorem, and
  stability criterion in the compiled paper (`stability_plot_method.tex`, Sections 2, 3.1, 3.2,
  3.3, 4, and Appendix A) is formalized on canonical Fréchet/Gateaux calculus, `2 × 2` real and
  complex matrix, symplectic-group (`Matrix.symplecticGroup (Fin 1) ℝ`), and time-ordered Dyson
  propagator (`TauCeti.linearPropagator`, `TauCeti.dysonSeriesLeft`) carriers.
- **Numerical commentary**: Empirical runtime comparisons and specific numerical quadrature schemes
  (symplectic Euler / trapezoidal integrators, Owren–Zennaro 5/4 Runge–Kutta, Marching Squares grid
  plots, and binary-search heuristics in Sections 3.2 and 4) are algorithmic implementation remarks
  rather than formal theorems; the exact differential equations, reciprocal coordinate-switching
  ODE, and extremal tongue-tip equations that drive those routines are formalized in full.

## Section-to-Module Mapping

| Paper section (`arXiv:2408.08390v1`) | Lean module | Key formalized results (in `Papers.arxiv_2408_08390`) |
|:--- |:--- |:--- |
| Section 2 (`\label{sec:general-method}`, eqs. (2.1)–(2.2)) & Section 4 reciprocal switching | `Papers/arxiv_2408_08390/ImplicitContour.lean` & `Papers/arxiv_2408_08390/ContourExistence.lean` | Coordinate partial derivatives `partialA` and `partialEps`; primary and reciprocal contour slope fields `contourSlopeA` and `contourSlopeEps`; implicit differentiation of level curves (`contour_ode_of_level_curveA`, `contour_ode_of_level_curveEps`); $c$-independent level conservation on order-connected sets (`level_eq_of_contour_odeA`, `level_eq_of_contour_odeEps`, and punctured-basepoint versions); local $C^n$ contour existence via the implicit function theorem (`exists_isOpen_contDiffOn_contourA`, `exists_isOpen_contDiffOn_contourEps`, `exists_contourA_or_contourEps_of_fderiv_ne_zero`); extremal-tangent criterion `partialA_eq_zero_of_isLocalExtr_level_curveEps`. |
| Section 3 & Section 3.1 (`\label{sec:application-to-hill-ode}`, eqs. (3.1)–(3.4)) | `Papers/arxiv_2408_08390/HillEquation.lean` & `Papers/arxiv_2408_08390/HillSpectrum.lean` | Scalar and companion Hill systems (`IsHillSolution`, `hillGenerator`, `hasDerivAt_hillStateVec_iff`); state-transition and monodromy matrices (`hillSTM`, `hillMonodromy`); Hamiltonian generator and symplectic monodromy (`isHamiltonianGenerator_hillGenerator`, `hillSTM_mem_symplecticGroup`, `det_hillSTM_eq_one`, Liouville identity `deriv_det_hillSTM_div_det_eq_trace`); unimodular spectral-radius equivalence `spectralRadius_hillMonodromy_le_one_iff` ($|\mathrm{Tr}\{\Theta(2\pi, 0)\}| \le 2$) and Floquet stability/instability trichotomy; closed-form unforced propagators across $a > 0$, $a = 0$, and $a < 0$, and resonant locus $a = n^2/4$ (`abs_trace_hillMonodromy_eps_zero_eq_two_iff`). |
| Section 3.1 open stability neighborhoods & Section 3.2 sensitivity IVPs (eqs. (3.6)–(3.8)) | `Papers/arxiv_2408_08390/HillSensitivity.lean` | Joint $C^1$ parameter dependence (`contDiff_hillSTM_zero`, `contDiff_hillMonodromy`), open elliptic stability neighborhoods away from $n^2/4$ (`exists_pos_nhds_stable_of_ne_nat_sq_div_four`), interior cosine-forcing stability witness (`exists_pos_eps_cos_stable_trace_ne_pm_two`), sensitivity matrix IVPs (`hasDerivAt_hillSensitivityA`, `hasDerivAt_hillSensitivityEps`, `eq_hillSensitivityA_iff`, `eq_hillSensitivityEps_iff`), and universal nonvanishing of $\partial_a \Theta(2\pi, 0)$ (`hillSensitivityA_two_pi_ne_zero`). |
| Section 3.2 (`\label{sec:hill-equation-stability-details}`, eq. (3.5) `\label{eq:ode-d-a-d-eps}`) & Section 4 | `Papers/arxiv_2408_08390/StabilityBoundaries.lean` & `Papers/arxiv_2408_08390/ArnoldTongues.lean` | Monodromy trace map `hillTraceMap` and boundary slope fields `hillBoundarySlopeA` and `hillBoundarySlopeEps`; stability-boundary ODE characterization and punctured/unpunctured trace conservation (`hill_boundary_ode_of_level_curveA`, `trace_hillMonodromy_eq_of_boundary_odeA_punctured`, `abs_trace_hillMonodromy_eq_two_of_boundary_odeA_nat_sq_div_four`, `abs_trace_hillMonodromy_eq_two_of_boundary_odeA_zero`); explicit sensitivity traces at $(0, 0)$ ($\mathrm{Tr}[\partial_a \Theta(2\pi, 0; 0, 0)] = -4\pi^2$) and local $C^1$ boundary existence and uniqueness at $(0, 0)$ (`exists_isOpen_contDiffOn_hillBoundary_zero`); gradient vanishing at $(n^2/4, 0)$ for $n \ge 1$ (`fderiv_hillTraceMap_nat_sq_div_four_eq_zero`), exact second-order Duhamel ray expansion `tendsto_ray_hillTraceMap_nat_sq_div_four`, Arnold tongue instability/stability cones, and primary Mathieu tongue instability (`exists_mathieu_primary_tongue_instability`). |
| Section 3.3 (`\label{sec:hill-equation-damped-stability-details}`, eq. (3.9), Theorem 3.1, eq. (3.10) `\label{eq:hill-stability-criterion-damped}`) & Appendix A (`\label{sec:damping-derivation}`, Lemma A.1, eqs. (A.1)–(A.6), Table A.1) | `Papers/arxiv_2408_08390/DampedHill.lean`, `Papers/arxiv_2408_08390/DampedStability.lean`, `Papers/arxiv_2408_08390/DampedBoundaries.lean`, & `Papers/arxiv_2408_08390.lean` | Damped Hill equation (`IsDampedHillSolution`, `dampedHillGenerator`, `dampedHillSTM`, `dampedHillMonodromy`); symplectic gauge transformation $K(\kappa)$ (`dampingTransformMatrix_mem_symplecticGroup`, `isDampedHillSolution_iff_isHillSolution_exp_mul`) and conjugacy `transformedHillMonodromy_eq_conj`; Lemma A.1 symplecticity of $e^{2\pi\kappa}\Theta(2\pi, 0)$ (`exp_two_pi_smul_dampedHillMonodromy_mem_symplecticGroup`) and trace scaling `trace_transformedHillMonodromy_eq`; detachment of damped Arnold tongues from $a > 0, \epsilon = 0$ when $\kappa \ne 0$ (`abs_trace_transformedHillMonodromy_eps_zero_lt_of_pos`); Theorem 3.1 instability above $2\cosh(2\pi\kappa)$ (`one_lt_spectralRadius_dampedHillMonodromy_of_two_mul_cosh_lt`, `exists_dampedHill_exp_growth_of_two_mul_cosh_lt`); exact spectral-radius and repaired damped-trace criterion $|\mathrm{Tr}[\Theta(2\pi, 0)]| \le 1 + e^{-4\pi\kappa}$ (`spectralRadius_dampedHillMonodromy_le_one_iff_damped_trace`); damped boundary ODE, extremal tongue-tip trace condition (`trace_hillSensitivityA_transformed_eq_zero_of_isLocalExtr`), and positive-damping counterexamples (`exists_pos_cos_damped_table1_discrepancy`). |
