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

public import Papers.arxiv_2411_08796.LevyOUSDE.CharFun
public import Papers.arxiv_2411_08796.LevyOUSDE.Noise
public import Papers.arxiv_2411_08796.LevyOUSDE.Pathwise

/-!
# Lévy-Driven Ornstein–Uhlenbeck SDE, Positive Exponential Jumps, and Characteristic Function

Umbrella module re-exporting the Section 4 (`lines 742–864`) formalization of Fabián Crocce and
Ernesto Mordecki, *Optimal stopping for Markov processes with positive jumps*
(`arXiv:2411.08796v1`):

1. **Pathwise Langevin / Ornstein–Uhlenbeck flow for arbitrary càdlàg paths**
   (`Papers.«arxiv-2411.08796».LevyOUSDE.Pathwise`): `ornsteinUhlenbeckDrivenPath`, càdlàg
   regularity, preservation of jump sizes and spectral positivity, the pathwise integral Langevin
   equation with both `X_s` and `X_{s^-}` integrands, pathwise uniqueness among càdlàg solutions,
   and the deterministic semigroup flow identity.
2. **Concrete Wiener–Poisson noise space, driving Lévy process, compensators, and moments**
   (`Papers.«arxiv-2411.08796».LevyOUSDE.Noise`): `expJumpLevyMeasure`, `LevyOUNoiseSpace`,
   `levyOUNoiseMeasure`, `levyOUBrownian`, `levyOUCompoundPoisson`, `levyOUDriver`,
   `levyOUProcess`, `integral_exp_neg_mul_jump_levyOUNoiseMeasure`,
   `levyOUCompensatedJumpMartingale`, `integral_levyOUCompensatedJumpMartingale`,
   `integral_levyOUProcess`, `integral_abs_levyOUProcess_le`, and
   `not_forall_integral_abs_levyOUProcess_le_without_init`.
3. **Discounted Dynkin identity, Green-operator inversion, characteristic function, and generator**
   (`Papers.«arxiv-2411.08796».LevyOUSDE.CharFun`):
   `integral_exp_neg_mul_levyOUProcess_sub_eq`, `tendsto_exp_neg_mul_integral_levyOUProcess`,
   `integral_Ioi_integral_levyOUProcess_eq`, `levyOUCharFun`, `levyOUCharFun_eq`,
   `deriv_levyOUCharFun`, `levyOUCharFun_sub_exp_eq_integral`, and
   `levyOUCharFun_one_sub_exp_eq_integral`.

## Main declarations

* `Papers.«arxiv-2411.08796».ornsteinUhlenbeckDrivenPath`,
  `Papers.«arxiv-2411.08796».isCadlag_ornsteinUhlenbeckDrivenPath`,
  `Papers.«arxiv-2411.08796».pathJump_ornsteinUhlenbeckDrivenPath`,
  `Papers.«arxiv-2411.08796».isSpectrallyPositivePath_ornsteinUhlenbeckDrivenPath`,
  `Papers.«arxiv-2411.08796».ornsteinUhlenbeckDrivenPath_eq_integral`,
  `Papers.«arxiv-2411.08796».ornsteinUhlenbeckDrivenPath_eq_integral_pathLeftLim`,
  `Papers.«arxiv-2411.08796».eq_ornsteinUhlenbeckDrivenPath_of_integral_pathLeftLim`,
  `Papers.«arxiv-2411.08796».ornsteinUhlenbeckDrivenPath_add_time`.
* `Papers.«arxiv-2411.08796».expJumpLevyMeasure`,
  `Papers.«arxiv-2411.08796».isSubordinatorLevyMeasure_expJumpLevyMeasure`,
  `Papers.«arxiv-2411.08796».LevyOUNoiseSpace`, `Papers.«arxiv-2411.08796».levyOUNoiseMeasure`,
  `Papers.«arxiv-2411.08796».levyOUBrownian`, `Papers.«arxiv-2411.08796».levyOUCompoundPoisson`,
  `Papers.«arxiv-2411.08796».levyOUDriver`,
  `Papers.«arxiv-2411.08796».isSpectrallyPositiveLevyProcess_levyOUDriver`,
  `Papers.«arxiv-2411.08796».levyOUProcess`.
* `Papers.«arxiv-2411.08796».integral_exp_neg_mul_jump_levyOUNoiseMeasure`,
  `Papers.«arxiv-2411.08796».levyOUCompensatedJumpMartingale`,
  `Papers.«arxiv-2411.08796».integral_levyOUCompensatedJumpMartingale`,
  `Papers.«arxiv-2411.08796».integral_levyOUProcess`,
  `Papers.«arxiv-2411.08796».integral_exp_neg_mul_levyOUProcess_sub_eq`,
  `ProbabilityTheory.tendsto_exp_neg_mul_integral_levyOUProcess`,
  `Papers.«arxiv-2411.08796».integral_abs_levyOUProcess_le`,
  `Papers.«arxiv-2411.08796».not_forall_integral_abs_levyOUProcess_le_without_init`,
  `Papers.«arxiv-2411.08796».integral_Ioi_integral_levyOUProcess_eq`.
* `Papers.«arxiv-2411.08796».levyOUCharFun`, `Papers.«arxiv-2411.08796».levyOUCharFun_eq`,
  `Papers.«arxiv-2411.08796».deriv_levyOUCharFun`,
  `Papers.«arxiv-2411.08796».levyOUCharFun_sub_exp_eq_integral`,
  `Papers.«arxiv-2411.08796».levyOUCharFun_one_sub_exp_eq_integral`.

## Source correspondence

* `crocce_mordecki_OSP_jumps.tex` (`arXiv:2411.08796v1`,
  `\label{section:application}`):
  * `\label{eq:orn-uhl-sde}`, `\label{eq:orn-uhl-sde-sol}` (`lines 744–753`):
    `ornsteinUhlenbeckDrivenPath`, `ornsteinUhlenbeckDrivenPath_eq_integral_pathLeftLim`,
    `eq_ornsteinUhlenbeckDrivenPath_of_integral_pathLeftLim`,
    `ornsteinUhlenbeckDrivenPath_add_time`.
  * Driving Lévy process $L_t = \sigma B_t + J_t$ (`lines 754–759`):
    `expJumpLevyMeasure`, `levyOUNoiseMeasure`, `levyOUDriver`,
    `isSpectrallyPositiveLevyProcess_levyOUDriver`, `levyOUProcess`.
  * `\label{eq:itoO-U}`, `\label{eq:defPoissRandMeasure}`, `\label{eq:itoO-U-expectation}`
    (`lines 766–810`): `integral_exp_neg_mul_jump_levyOUNoiseMeasure`,
    `integral_levyOUCompensatedJumpMartingale`, `integral_levyOUProcess`,
    `integral_exp_neg_mul_levyOUProcess_sub_eq`, `tendsto_exp_neg_mul_integral_levyOUProcess`,
    `integral_abs_levyOUProcess_le`, `integral_Ioi_integral_levyOUProcess_eq`.
  * `\label{eq:hxtz}` (`lines 827–844`): `levyOUCharFun`, `levyOUCharFun_eq`,
    `deriv_levyOUCharFun`, `levyOUCharFun_sub_exp_eq_integral`,
    `levyOUCharFun_one_sub_exp_eq_integral`.

## Formalization notes

* Section 4, line 806 (`arXiv:2411.08796v1`): the stated first-moment bound
  $\mathbb{E}_x(|X_t|) \le \frac{1}{\sqrt{\pi\gamma}} + \frac{\lambda t}{\beta}$ omits the
  decaying initial-state term $|x| e^{-\gamma t}$ (as well as the volatility scale $|\sigma|$ when
  $\sigma \ne 1$); at $t = 0$, $\mathbb{E}_x(|X_0|) = |x|$, which exceeds
  $\frac{1}{\sqrt{\pi\gamma}}$ whenever $|x| > \frac{1}{\sqrt{\pi\gamma}}$
  (`not_forall_integral_abs_levyOUProcess_le_without_init`). Including $|x| e^{-\gamma t}$ and
  $|\sigma|$ yields the global bound
  $\mathbb{E}_x(|X_t|) \le |x| e^{-\gamma t} + \frac{|\sigma|}{\sqrt{\pi\gamma}} +
  \frac{\lambda t}{\beta}$ (`integral_abs_levyOUProcess_le`), which still implies Fubini
  interchangeability on finite and discounted infinite horizons.
* Section 4, lines 831–843 (`\eqref{eq:hxtz}`, `arXiv:2411.08796v1`): the diffusion generator term
  is written $-\frac{z^2}{2}$, specializing the general volatility parameter $\sigma$ of line 754
  to $\sigma = 1$ (and line 803 contains a minor intermediate display typo $\sigma\,dJ_s$,
  corrected on line 804). Both the general-$\sigma$ identity
  (`levyOUCharFun_sub_exp_eq_integral`) and the $\sigma = 1$ specialization
  (`levyOUCharFun_one_sub_exp_eq_integral`) are formalized here.
-/
