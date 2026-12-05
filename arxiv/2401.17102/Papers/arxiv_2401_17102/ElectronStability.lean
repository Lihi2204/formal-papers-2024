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

public import Papers.arxiv_2401_17102.ElectronStability.Helpers
public import Papers.arxiv_2401_17102.ElectronStability.DampingX
public import Papers.arxiv_2401_17102.ElectronStability.DampingY
public import Papers.arxiv_2401_17102.ElectronStability.Growth
public import Papers.arxiv_2401_17102.ElectronStability.Lower

/-!
# Linearized Electron Euler–Poisson Stability Estimates, Residual Lower Bound, and Refutation

This umbrella module re-exports the stability constants, modewise helpers, horizontal and vertical
inviscid damping bounds (`\eqref{eepfl:pux}`, `\eqref{eepfl:puy}`), growth bound
(`\eqref{eepfl:qut}`), Remark 1.2 negative-order Sobolev extensions, repaired Duhamel residual
lower bound, and formal refutations of Theorem `\ref{eeth:que}` for `ElectronLinearizedSolution`.

## Main declarations

* `Papers.«arxiv-2401.17102».electronPuxC`, `Papers.«arxiv-2401.17102».electronPuyC`,
  `Papers.«arxiv-2401.17102».electronQutC`, `Papers.«arxiv-2401.17102».electronQueLowerC`:
  explicit positive constants (with `*_def` and `*_pos` lemmas) in `ElectronStability.Helpers`.
* `Papers.«arxiv-2401.17102».electron_uqp_pux`, `Papers.«arxiv-2401.17102».electron_uqp_puy`,
  `Papers.«arxiv-2401.17102».electron_uqp_qut`, `Papers.«arxiv-2401.17102».electron_uqp`:
  Theorem `\ref{eepth:uqp}` (`\eqref{eepfl:pux}`–`\eqref{eepfl:qut}`) in `DampingX`, `DampingY`,
  and `Growth`.
* `Papers.«arxiv-2401.17102».electron_uqp_qut_negSobolev_of_nonneg`,
  `Papers.«arxiv-2401.17102».electron_uqp_qut_negSobolev`:
  negative-order Sobolev `H^{-r}` extension (Remark 1.2) in `ElectronStability.Growth`.
* `Papers.«arxiv-2401.17102».electronResidual`,
  `Papers.«arxiv-2401.17102».electronResidualNormSq`,
  `Papers.«arxiv-2401.17102».electron_que_repaired`,
  `Papers.«arxiv-2401.17102».electron_que_at_zero`,
  `Papers.«arxiv-2401.17102».electron_lower_bound_not_timeIndependent`,
  `Papers.«arxiv-2401.17102».electron_lower_bound_not_initialNormFunction`,
  `Papers.«arxiv-2401.17102».electronStability_hypotheses_nonvacuous`:
  repaired residual lower bound, `t = 0` lower bound, formal refutations of `\ref{eeth:que}`, and
  non-vacuity witness in `ElectronStability.Lower`.

## Source correspondence

* Section 1 (`\label{se:1}`), Theorem `\ref{eepth:uqp}` (`\eqref{eepfl:pux}`–`\eqref{eepfl:qut}`),
  Remark 1.2, and Section 4 (`\label{se:4}`) ↔
  `ElectronStability.{Helpers,DampingX,DampingY,Growth}`.
* Section 1, Theorem `\ref{eeth:que}` and Section 4 (`main.tex:319-325, 824`) ↔
  `ElectronStability.Lower`.

## Formalization notes

* Theorem `\ref{eeth:que}` (`main.tex:319-325, 824`) claims a positive time-independent /
  initial-norm lower-bound prefactor `C^{in}_σ` globally for `t ≥ 0`. This claim is refuted in
  `ElectronStability.Lower` (`electron_lower_bound_not_timeIndependent`,
  `electron_lower_bound_not_initialNormFunction`) using `electronVanishingWavepacket`; the sound
  residual estimate holds with the time-dependent Duhamel residual `electronResidual`
  (`electron_que_repaired`), and finiteness of `electronResidualNormSq` uses
  `ψ_-^{in} ∈ L^2_x H^{-2}_y` rather than `H^{-3/2}_x H^{-2}_y`.
-/
