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

public import Papers.arxiv_2401_17102.IonStability.Helpers
public import Papers.arxiv_2401_17102.IonStability.DampingX
public import Papers.arxiv_2401_17102.IonStability.DampingY
public import Papers.arxiv_2401_17102.IonStability.Growth
public import Papers.arxiv_2401_17102.IonStability.Lower

/-!
# Linearized Ion Euler–Poisson Stability Estimates, Residual Lower Bound, and Refutation

This umbrella module re-exports the stability constants, modewise helpers, horizontal and vertical
inviscid damping bounds (`\eqref{fl:pux}`, `\eqref{fl:puy}`), growth bound (`\eqref{fl:qut}`),
Remark 1.2 negative-order Sobolev extensions, repaired Duhamel residual lower bound, and formal
refutations of Theorem `\ref{th:que}` for `IonLinearizedSolution`.

## Main declarations

* `Papers.«arxiv-2401.17102».ionPuxC`, `Papers.«arxiv-2401.17102».ionPuyC`,
  `Papers.«arxiv-2401.17102».ionQutC`, `Papers.«arxiv-2401.17102».ionQueLowerC`:
  explicit positive constants (with `*_def` and `*_pos` lemmas) in `IonStability.Helpers`.
* `Papers.«arxiv-2401.17102».ion_uqp_pux`, `Papers.«arxiv-2401.17102».ion_uqp_puy`,
  `Papers.«arxiv-2401.17102».ion_uqp_qut`, `Papers.«arxiv-2401.17102».ion_uqp`:
  Theorem `\ref{th:uqp}` (`\eqref{fl:pux}`–`\eqref{fl:qut}`) in `DampingX`, `DampingY`,
  and `Growth`.
* `Papers.«arxiv-2401.17102».ion_uqp_qut_negSobolev_of_nonneg`,
  `Papers.«arxiv-2401.17102».ion_uqp_qut_negSobolev`:
  negative-order Sobolev `H^{-r}` extension (Remark 1.2) in `IonStability.Growth`.
* `Papers.«arxiv-2401.17102».ionResidual`, `Papers.«arxiv-2401.17102».ionResidualNormSq`,
  `Papers.«arxiv-2401.17102».ion_que_repaired`, `Papers.«arxiv-2401.17102».ion_que_at_zero`,
  `Papers.«arxiv-2401.17102».ion_lower_bound_not_timeIndependent`,
  `Papers.«arxiv-2401.17102».ion_lower_bound_not_initialNormFunction`,
  `Papers.«arxiv-2401.17102».ionStability_hypotheses_nonvacuous`:
  repaired residual lower bound, `t = 0` lower bound, formal refutations of `\ref{th:que}`, and
  non-vacuity witness in `IonStability.Lower`.

## Source correspondence

* Section 1 (`\label{se:1}`), Theorem `\ref{th:uqp}` (`\eqref{fl:pux}`–`\eqref{fl:qut}`),
  Remark 1.2, and Section 3 (`\label{se:3}`) ↔ `IonStability.{Helpers,DampingX,DampingY,Growth}`.
* Section 1, Theorem `\ref{th:que}` and Section 3 (`main.tex:241-249, 595-619`) ↔
  `IonStability.Lower`.

## Formalization notes

* Theorem `\ref{th:que}` (`main.tex:241-249, 595-619`) claims a positive time-independent /
  initial-norm lower-bound prefactor `C^{in}_δ` globally for `t ≥ 0`. This claim is refuted in
  `IonStability.Lower` (`ion_lower_bound_not_timeIndependent`,
  `ion_lower_bound_not_initialNormFunction`) using `ionVanishingWavepacket`; the sound residual
  estimate holds with the time-dependent Duhamel residual `ionResidual` (`ion_que_repaired`), and
  finiteness of `ionResidualNormSq` uses `ψ_+^{in} ∈ L^2_x H^{-2}_y` rather than
  `H^{-3/2}_x H^{-2}_y`.
-/
