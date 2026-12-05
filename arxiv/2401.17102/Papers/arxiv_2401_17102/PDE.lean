module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueke Pu, Wenli Zhou, Dongfen Bian, "Linear
   stability analysis of the Couette flow for the 2D Euler-Poisson system", arXiv:2401.17102,
   https://arxiv.org/abs/2401.17102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.17102/README.md.
-/

public import Papers.arxiv_2401_17102.PDE.Calculus
public import Papers.arxiv_2401_17102.PDE.Lagrangian
public import Papers.arxiv_2401_17102.PDE.SharedCore
public import Papers.arxiv_2401_17102.PDE.Ion
public import Papers.arxiv_2401_17102.PDE.Electron

/-!
# Linearized 2D Euler–Poisson PDEs near Couette Flow: Lagrangian, Fourier, and Duhamel Bridge

This umbrella module re-exports the periodic-strip differential operators, Couette steady-state
verifications, $C^2$ and vertical-envelope regularity infrastructure, Lagrangian Fourier calculus,
and the `IonLinearizedSolution` and `ElectronLinearizedSolution` Duhamel and Helmholtz bridges.

## Main declarations

* `Papers.«arxiv-2401.17102».stripDerivT`, `Papers.«arxiv-2401.17102».stripDiv`,
  `Papers.«arxiv-2401.17102».stripCurl`, `Papers.«arxiv-2401.17102».stripLaplacian`,
  `Papers.«arxiv-2401.17102».stripVecL2Norm`:
  differential operators and vector $L^2$ norm on `PeriodicStrip`.
* `Papers.«arxiv-2401.17102».couette_satisfies_twoFluid`,
  `Papers.«arxiv-2401.17102».couette_satisfies_electron_nonlinear`,
  `Papers.«arxiv-2401.17102».couette_satisfies_ion_nonlinear`:
  Couette steady-state verification for the nonlinear Euler–Poisson systems.
* `Papers.«arxiv-2401.17102».IsStripSmooth2`,
  `Papers.«arxiv-2401.17102».HasLocalVerticalEnvelope`,
  `Papers.«arxiv-2401.17102».HasOrder2VerticalEnvelopes`,
  `Papers.«arxiv-2401.17102».IonLinearizedSolution`,
  `Papers.«arxiv-2401.17102».ElectronLinearizedSolution`:
  regularity predicates, linearized solution structures, and steady-shear witnesses.
* `Papers.«arxiv-2401.17102».IonLinearizedSolution.zero_x_mean_modes`,
  `Papers.«arxiv-2401.17102».IonLinearizedSolution.symmVec_duhamel`,
  `Papers.«arxiv-2401.17102».IonLinearizedSolution.helmholtz_normSq_formulas`,
  `Papers.«arxiv-2401.17102».ElectronLinearizedSolution.zero_x_mean_modes`,
  `Papers.«arxiv-2401.17102».ElectronLinearizedSolution.symmVec_duhamel`,
  `Papers.«arxiv-2401.17102».ElectronLinearizedSolution.helmholtz_normSq_formulas`:
  zero-$x$-mean persistence, symmetrized Duhamel formulas, and sheared Helmholtz norms.

## Source correspondence

* Section 1 (`\label{se:1}`), eqs. `\eqref{2fluid}`, `\eqref{eepfl:wie}`–`\eqref{eepfl:e0w}`,
  `\eqref{fl:wie}`–`\eqref{fl:e0w}`, `\eqref{eq:ain}`–`\eqref{eq:in0}`,
  `\eqref{eepeq:ain}`–`\eqref{eepeq:in0}` ↔ Couette steady state, solution structures, and
  $k = 0$ zero-$x$-mean persistence.
* Section 2 (`\label{se:2}`), eqs. `\eqref{eq:xyt}`–`\eqref{eq:pta}` ↔ `stripShear` and
  `stripAlpha`.
* Section 3 (`\label{se:3}`), eqs. `\eqref{fl:pit}`–`\eqref{eq:srt}` ↔
  `IonLinearizedSolution` sheared Fourier and Duhamel bridge.
* Section 4 (`\label{se:4}`), eqs. `\eqref{eepfl:pit}`–`\eqref{eepeq:srt}` ↔
  `ElectronLinearizedSolution` sheared Fourier and Duhamel bridge.
-/
