module

/- Source paper attribution (adapted work):
   Adapted from: Fabián Crocce and Ernesto Mordecki, "Optimal stopping for Markov processes with
   positive jumps", arXiv:2411.08796 (v1), https://arxiv.org/abs/2411.08796. Copyright (c) 2024
   Fabián Crocce and Ernesto Mordecki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import Papers.arxiv_2411_08796.GreenFourier.Density
public import Papers.arxiv_2411_08796.GreenFourier.Examples
public import Papers.arxiv_2411_08796.GreenFourier.FourierODE

/-!
# Green Kernel Density, Fourier Transform ODE, and Complex Error-Function Examples

Umbrella module re-exporting the Green-kernel Fourier transform and worked Ornstein–Uhlenbeck
examples of Section 4 (`lines 821–956` of `arXiv:2411.08796v1`):

* `Papers.«arxiv-2411.08796».GreenFourier.Density`: transition Lebesgue density
  `levyOUTransitionDensity`, discounted Green kernel density `levyOUGreenDensity`, and Fourier
  transform `levyOUGreenFourier` (`lines 821–826`, `848`, `865–869`).
* `Papers.«arxiv-2411.08796».GreenFourier.FourierODE`: first-order frequency ODE
  `levyOUGreenFourier_ode` (`\eqref{eq:ecuacion}`), homogeneous integrating factor
  `levyOUHomogeneousFactor`, explicit quadrature formula `levyOUGreenFourier_eq_explicit_integral`
  (`\eqref{eq:Ggorro}`), and zero-frequency limit `tendsto_explicit_levyOUGreenFourier_zero`
  (`lines 850–906`).
* `Papers.«arxiv-2411.08796».GreenFourier.Examples`: closed-form `Complex.erf` evaluations
  `exampleJumpOUGreenFourierFormula` (`\alpha = \gamma = \lambda = 1`, `lines 909–916`) and
  `exampleDiffusionOUGreenFourierFormula` (`\alpha = \gamma = 1`, `\lambda = 0`,
  `lines 937–944`), their equality with the Laplace–Fourier integrals of `levyOUCharFun`, and
  their punctured-origin limit `1` as `z → 0`.

## Source correspondence

* `crocce_mordecki_OSP_jumps.tex` (`arXiv:2411.08796v1`,
  `\label{section:application}`, `lines 821–956`).

## Formalization notes

* Section 4, lines 851–905 (`\eqref{eq:ecuacion}` and `\eqref{eq:Ggorro}`, `arXiv:2411.08796v1`):
  the diffusion terms specialize the general volatility parameter $\sigma$ of line 754 to
  $\sigma = 1$; both the general-$\sigma$ and $\sigma = 1$ formulas are formalized.
-/
