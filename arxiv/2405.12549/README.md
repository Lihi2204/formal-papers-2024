# Formalization of *The Schwarzian Approach in Sturm-Liouville Problems* (`arXiv:2405.12549v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

During formal verification against `paper_schwarzian.tex`
(`arXiv:2405.12549v1`), two local typographical discrepancies were identified in Appendix C. Both items leave the main theory unaffected and are documented below
with compiling Lean counterexamples and amended statements in
[AxisAsymptotics.lean](Papers/arxiv_2405_12549/AxisAsymptotics.lean).

1. **Appendix C, $m \ne 0$ near-axis expansion of $1/Y$ (`paper_schwarzian.tex`, line 1071)**
   - **Printed statement**: Substituting $\Phi_1 \approx \Phi_{1\,\mathrm{axis}} + C_0 \varpi^{2|m|}$,
     $\mathcal{Y}_3 \approx \frac{C_0 |m|}{d_{12}}\varpi^{2|m|}$, and
     $\mathcal{Y}_4 \approx \frac{|m| - d_{11}}{d_{12}}$ (line 1070) into Eq. (48)
     ($\frac{1}{Y} = \mathcal{Y}_4 - \mathcal{Y}_3 \cot\frac{\Phi_1 + C}{2}$), line 1071 prints an
     extraneous factor of $2$ in the denominator of the cotangent coefficient:
     $$\frac{1}{Y} \approx -\frac{C_0 |m|}{2 d_{12}}\varpi^{2|m|}\cot\frac{\Phi_{1\,\mathrm{axis}} + C + C_0\varpi^{2|m|}}{2} + \frac{|m| - d_{11}}{d_{12}}.$$
   - **Counterexample**: Under all standing $m \ne 0$ hypotheses ($m = 1$, $d_{11} = 0$,
     $d_{12} = 1$, $d_{21} = 1$, $d_{22} = 0$, $C_0 = 1$, $\Phi_{1\,\mathrm{axis}} = 0$, $C = 0$,
     $n = 0$), the literal line-1071 formula converges to $-d_{11}/d_{12} = 0$ as $\varpi \to 0^+$
     rather than the acceptable limit $-(|m| + d_{11})/d_{12} = -1$ stated on line 1074
     (`appendixC_line1071_extra_two_counterexample`).
   - **Formalization**: Removing the extraneous factor of $2$ yields the exact Eq. (48) substitution
     $-\frac{C_0 |m|}{d_{12}}\varpi^{2|m|}\cot\frac{\Phi_{1\,\mathrm{axis}} + C + C_0\varpi^{2|m|}}{2} + \frac{|m| - d_{11}}{d_{12}}$
     (`stabilityPhiSplit_axisNonzeroM_eq`), which converges to $\frac{|m| - d_{11}}{d_{12}}$ away
     from quantization (`tendsto_stabilityPhiSplit_axisNonzeroM_nonquantized`) and to
     $-\frac{|m| + d_{11}}{d_{12}}$ whenever $\Phi_{1\,\mathrm{axis}} + C = 2 n \pi$
     (`tendsto_stabilityPhiSplit_axisNonzeroM_quantized`).

2. **Appendix C, $m = 0$ near-axis quantization condition (`paper_schwarzian.tex`, line 1097)**
   - **Printed statement**: Line 1097 writes *"for $\Phi_{1\,\mathrm{axis}} + C_0 = 2 n \pi$ the
     resulting $\frac{1}{Y} \approx -\frac{2}{b_{12}\varpi^2}$ is the acceptable solution"*, writing
     the quadratic series coefficient $C_0$ in place of the additive phase constant $C$ from Eq. (48).
   - **Counterexample**: Taking $\Phi_{1\,\mathrm{axis}} = 0$, $C_0 = 2\pi$, $C = \pi$, $n = 1$,
     $b_{12} = 1$, $b_{21} = 1$ satisfies $\Phi_{1\,\mathrm{axis}} + C_0 = 2 n \pi$ with $C_0 \ne 0$
     and $b_{12} \ne 0$, yet $\varpi^2 / Y(\varpi) \to 0 \ne -2/b_{12} = -2$ as $\varpi \to 0^+$
     (`appendixC_line1097_C0_vs_C_counterexample`).
   - **Formalization**: Replacing $C_0$ by $C$ gives the genuine quantization condition
     $\Phi_{1\,\mathrm{axis}} + C = 2 n \pi$, under which $\varpi^2 / Y(\varpi) \to -2/b_{12}$ as
     $\varpi \to 0^+$ (`tendsto_sq_mul_stabilityPhiSplit_axisZeroM_quantized`).

## Source & Attribution

- **Title**: *The Schwarzian Approach in Sturm-Liouville Problems*
- **Author(s)**: Nektarios Vlahakis
- **Copyright**: Copyright © 2024 Nektarios Vlahakis (`\copyrightyear{2024}`)
- **Source**: https://arxiv.org/abs/2405.12549 (`arXiv:2405.12549v1`); DOI: https://doi.org/10.3390/sym16060648; Symmetry 2024, 16, 648
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All formalized definitions, differential-equation equivalences, gauge transformations, asymptotic
limits, quantum-mechanical eigenfunction problems, magnetohydrodynamic stability reductions, and
boundary-quantization characterizations from Vlahakis (`arXiv:2405.12549v1`) are proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Scope note on numerical figures**: Sections 4 and 6 of the paper include numerical ODE
  integrations, Morse/Harmonic/Paine numerical eigenvalue plots, and floating-point Spectral Web
  isocontour visualizations (Figures 1–5). This formalization proves the exact analytical results
  underlying those figures—exact eigenvalues $\varepsilon_n = \lambda^2 - (\lambda - n - 1/2)^2$
  and $\varepsilon_n = n + 1/2$ (for all $n \in \mathbb{N}$ via `Polynomial.hermite`), asymptotic
  branch limits, Prüfer phase quantization for the Paine problem, and Cohn's interior (`Complex.besselJ`)
  and exterior (`Complex.kummerU`) analytical Riccati solutions—rather than reproducing numerical
  floating-point plots.
- **Discrepancies**: Two local typographical slips in Appendix C are documented with compiling
  counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

### Supporting Foundation (`PaperLib/`)

- [`PaperLib/Analysis/ODE/Schwarzian.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/Schwarzian.lean)
  — Paper-independent ODE theory of the curve Schwarzian `ODE.curveSchwarzian` (bridged to
  `Dynamics.schwarzian` and `TauCeti.schwarzian`), pre-Schwarzian identity, Möbius vanishing and
  post-/pre-composition invariance, analytic cocycle chain rule, half-angle tangent identities,
  Hille's Schwarz–Hill correspondence (`ODE.curveSchwarzian_div_of_hill`,
  `ODE.hill_linear_comb_of_curveSchwarzian`), and `ODE.liouvilleInvariant` normal-form identity.

### Paper Modules (`Papers.arxiv_2405_12549`)

- [Minimalist.lean](Papers/arxiv_2405_12549/Minimalist.lean) — **Section 2** (`\label{secminimalist}`, Eqs. 1–5) and
  **Appendix A** (`\label{appendixschwarzian}`, Eqs. 32–39): generalized Sturm–Liouville
  equations (`IsGenSturmLiouvilleOn`, bridged to `ODE.IsSturmLiouvilleSolOn`), minimalist ratio
  `minimalistRatio`, Riccati equation (`IsMinimalistRiccatiOn`, bridged to `ODE.IsRiccatiSolOn`),
  generalized cotangent phase ODE equivalence (`cotangentAnsatzReal_riccati_iff_phaseODE`,
  `cotangentAnsatzComplex_riccati_iff_phaseODE`, and Prüfer specialization via `ODE.IsPruferSolOn`),
  Schwarzian-$g$/$\Phi$ system definitions, and Appendix A Schwarzian properties including
  `appendixA_reciprocal_deriv_hill`.
- [SchwarzianApproach.lean](Papers/arxiv_2405_12549/SchwarzianApproach.lean) — **Sections 3.1–3.2**
  (`\label{secschwarzian}`, Eqs. 6–17, Endnote 1): Liouville normal-form equivalence, Schwarzian-$g$
  system solutions and Riccati splitting, quadratic $g'$ equivalence, $SL_2$ Möbius
  initial-condition gauge invariance (`isSchwarzianGSystemComplexOn_moebius_gauge`), Schwarzian-$\Phi$
  system and $\sqrt{F_2}$ branch eigenfunction reconstruction, trigonometric and complex-exponential
  gauge equivalences, and phase-independence specialization of Section 2 Eq. (5).
- [AsymptoticsAndQuantum.lean](Papers/arxiv_2405_12549/AsymptoticsAndQuantum.lean) — **Sections 3.3, 3.4, and 4**
  (`\label{secNon-Diverging}`, Eqs. 18–22, Endnotes 2–3): asymptotic branch
  reversal (`schwarzianG_asymptotic_branch_reversal_complex`), exact complex oscillator (1- and
  3-parameter general solutions), complex-exponential splitting Eq. (18), quantization conditions
  Eqs. (19–22), $F_2 f_1^2$ invariant, initial-point stationarity $\Phi''=\Phi'''=0$, Morse
  potential (`morseGroundState_sturmLiouville_and_asymptotics`, `morseFeaturedBenchmark_lam5_n2`),
  quantum harmonic oscillator bound states for all $n \in \mathbb{N}$ via `Polynomial.hermite`
  (`harmonicOscillator_bound_states`), and the Paine spectral problem via `ODE.IsPruferSolOn`.
- [StabilitySystems.lean](Papers/arxiv_2405_12549/StabilitySystems.lean) — **Section 5** and
  **Appendix B** (`\label{appendixsturmstability}`, Eqs. 23–30, 40–62): $2 \times 2$ linear
  stability system (`StabilityCoeffs`, `IsStabilityODESystemOn`), scalar Sturm–Liouville and
  oscillator reductions, Riccati equations for $Y = y_1/y_2$ and $1/Y$, all four
  Schwarzian-$g$/$\Phi$ stability systems via index-swap duality, and the symmetrical
  $(\mathcal{Y}, \Phi_1, \Phi_2)$ system (`IsSymmetricalStabilityPhiOn`).
- [AxisAsymptotics.lean](Papers/arxiv_2405_12549/AxisAsymptotics.lean) — **Appendix C**:
  near-axis $\varpi \to 0^+$ invariants and power-law Schwarzian behavior for $m \ne 0$ and $m = 0$,
  repaired quantized limits, failure of $g_2'(\varpi) = \varpi^{-1} \to 0$ when $m = 0$, and
  compiling counterexamples for lines 1071 and 1097.
- [CylindricalJets.lean](Papers/arxiv_2405_12549/CylindricalJets.lean) — **Appendix D** (`\label{appendixnonrelmhdeqs}`,
  Eqs. 63–67) and **Section 6** (`\label{secexamplestability}`, Endnote 5): radial MHD equilibrium
  (`IsMHDEquilibriumOn`), linearized stability coefficients (`mhdStabilityCoeffs`), trace-free
  property, $m \mapsto -m$ symmetry for $B_{0z} = 0$, hydrodynamic axis limits, Cohn's interior
  (`Complex.besselJ`) and exterior (`Complex.kummerU`) analytical Riccati solutions for unstable
  modes `0 < ω.im`, interface quantization equivalences, and `cohn_benchmark_joint_witness`.
- [Papers/arxiv_2405_12549.lean](Papers/arxiv_2405_12549/) — Umbrella module importing all six
  paper modules.
