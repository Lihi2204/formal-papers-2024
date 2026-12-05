module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrishav Das, Eliot Nychka, Raktim
   Bhattacharya, "Quantifying Maximum Actuator Degradation for a Given $H_2/H_{\infty}$
   Performance with Full-State Feedback Control", arXiv:2403.01333 (v1),
   https://arxiv.org/abs/2403.01333. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01333.ActuatorBounds
public import Papers.arxiv_2403_01333.HInftyFrequencyBridge
public import Papers.arxiv_2403_01333.HInftyTheorem
public import Papers.arxiv_2403_01333.H2Theorem

/-!
# Technical Results Umbrella: $\mathcal{H}_\infty$ and $\mathcal{H}_2$ Convex Formulations

This module re-exports the modular formalization of Section III (`technical_results.tex`) of
`arXiv:2403.01333v1`:

- `Papers.«arxiv-2403.01333».ActuatorBounds`: actuator DC-gain LMI `actuatorGainLMIMat`, actuator
  noise scaling `actuatorNoiseWeight` (Remark 3), convex objective `degradationObjective` /
  `degradationObjectiveLp`, passive feedback decoupling `passiveFeedbackV`, and actuator channel
  frequency response `actuatorChannelFreqResponse`.
- `Papers.«arxiv-2403.01333».HInftyFrequencyBridge`: Bounded Real Lemma matrix `brlMatrix`
  (Eq. (6)), diagonal congruence to `Matrix.brlThreeBlockMatrix`, algebraic dissipation, finite-
  horizon time-domain $\mathcal{L}_2$-gain bound, and `RobustControl.hInftyNorm` bounds.
- `Papers.«arxiv-2403.01333».HInftyTheorem`: Theorem 1 (`hInftyLMIMat`, `IsHInftyFeasible`,
  `convex_isHInftyFeasible`, `hInfty_performance_guarantee`, `hInfty_strict_performance_guarantee`,
  and disproofs `not_negSemidef_hInftyLMIMatUnnegated_of_pos` and
  `not_negSemidef_hInftyLMIMatUnnegated_of_C_z_ne_zero` of the un-negated printed LMI display).
- `Papers.«arxiv-2403.01333».H2Theorem`: Theorem 2 (`h2LyapunovLMIMat`, `h2OutputLMIMat`,
  `IsH2Feasible`, `convex_isH2Feasible`, `h2_performance_guarantee`,
  `h2_strict_performance_guarantee`, `h2_norm_performance_guarantee`, and counterexample
  `h2_printed_norm_bound_counterexample`).
-/
