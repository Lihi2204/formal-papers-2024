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

public import Papers.arxiv_2411_08796.MarkovPreliminaries.Basic
public import Papers.arxiv_2411_08796.MarkovPreliminaries.Dynkin
public import Papers.arxiv_2411_08796.MarkovPreliminaries.Generator

/-!
# Preliminaries on Standard Markov Processes, Green Kernels, Generators, and Dynkin's Formula

Umbrella module re-exporting Section 2 (*Preliminaries*, lines 322–455 before *Main results*) of
Fabián Crocce and Ernesto Mordecki, *"Optimal stopping for Markov processes with positive jumps"*
(`arXiv:2411.08796v1`):

* `Papers.«arxiv-2411.08796».MarkovPreliminaries.Basic`: right-continuous stopping times, discount
  factors `expNegDiscount`, `IsLeftQuasiContinuous`, `IsStandardMarkovProcess` (`Definition 2.1`),
  Borel début bridge `isStoppingTime_hittingAfter`, strong Markov post-shift disintegration
  `lintegral_mul_postShift`, `greenMeasure`, `resolvent`, `measurable_greenMeasure`, and Fubini
  resolvent identity `resolvent_eq_integral_greenMeasure`.
* `Papers.«arxiv-2411.08796».MarkovPreliminaries.Generator`: α-killed process `killedProcess`,
  extended domains `InExtendedDomain` (`𝒟`) and `InKilledExtendedDomain` (`𝒟_α`), inclusion
  `inKilledExtendedDomain_of_inExtendedDomain` (`𝒟 ⊆ 𝒟_α` with `A_α f = Af - α f`), and
  resolvent–generator inversion `eq_integral_neg_killedGenerator_greenMeasure`
  (`\eqref{eq:invExtended}`).
* `Papers.«arxiv-2411.08796».MarkovPreliminaries.Dynkin`: strong Markov Green-measure splitting
  `lintegral_greenMeasure_eq_preTau_add_postTau`, Dynkin's formula for α-resolvents
  `dynkin_formula_resolvent` (`\eqref{eq:dynFormMarkov}`), and `HasNoNegativeJumps` with closed,
  open, and singleton pathwise hitting identities.

## Source correspondence

* `crocce_mordecki_OSP_jumps.tex` (`arXiv:2411.08796v1`, Section 2,
  lines 322–455).
-/
