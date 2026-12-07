# Formalization of *Asymptotic and Finite Sample Analysis of Nonexpansive Stochastic Approximations with Markovian Noise*

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ethan Blaser and Shangtong Zhang, *Asymptotic and Finite Sample Analysis of Nonexpansive Stochastic Approximations with Markovian Noise* (`arXiv:2409.19546v5`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no external axioms.

## Source & Attribution

- **Title**: *Asymptotic and Finite Sample Analysis of Nonexpansive Stochastic Approximations with Markovian Noise*
- **Author(s)**: Ethan Blaser, Shangtong Zhang
- **Copyright**: Copyright © 2025 Ethan Blaser, Shangtong Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.19546 (`arXiv:2409.19546v5`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, assumptions, lemmas, theorems, corollaries, and proofs of `main.tex` (`arXiv:2409.19546v5`) are formalized in namespace `Papers.arxiv_2409_19546` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Almost sure convergence (Theorem 2.6)**: proved in `Papers.arxiv_2409_19546.main_convergence_result` (and unichain generalization `main_convergence_result_of_unichain`), including the full Poisson decomposition (Section 2), $L^2$ martingale-difference analysis, and Beppo Levi finiteness chain (Lemma A.4 and Lemmas B.3–B.15).
- **Finite-sample expected residual rates (Theorem 3.1)**: proved in `Papers.arxiv_2409_19546.conv_rate_tauClock`, `conv_rate_rpow` ($O(n^{-(1-b)/2})$ for $4/5 < b < 1$), and `conv_rate_log` ($O((\log n)^{-1/2})$ for $b = 1$), together with the full Bravo–Cominetti inexact KM bound (Lemma A.1), Corollaries C.1–C.3, Lemma C.4, and the step-size convolution estimate (Lemma C.5).
- **Extension of Borkar's theorem (Appendix D, Theorem D.6 and Lemma D.7)**: proved in `Papers.arxiv_2409_19546.borkar_extension_thm1` and `borkar_extension_thm2` (extending Theorem 2.1 / Ch. 2 Theorem 2 and Theorem 1 of Borkar (2009) to asymptotic rate-of-change perturbations `HasAsymptoticRateOfChange`), plus the finite-dimensional $L^2$ martingale Kushner–Clark criterion and the ODE contraction specialization `tendsto_borkarIterate_neg_id_ae_zero`.
- **Tabular average-reward TD learning (Section 4.2, Theorem 4.2)**: proved directly from the Poisson equation on the augmented edge chain `AugEdge`, Hilbert-space martingale orthogonality, and the martingale strong law of large numbers in `Papers.arxiv_2409_19546.avgRewardTD_convergence` (establishing both $\mathbb{E}[|J_t - \bar{J}_\pi|^2] = O(1/t)$ and $t^\delta |J_t - \bar{J}_\pi| \to 0$ a.s. for $\delta < 1/2$, under standard Lean axioms).
- **Joint-domain non-vacuity and formalization adjustments**: every hypothesis package is jointly inhabited on a non-constant 2-state irreducible aperiodic Markov chain/MDP in `Papers.arxiv_2409_19546.ErrataWitnesses`, and the minor discrepancies in `arXiv:2409.19546v5` are cleanly repaired (with formal witness theorems under standard Lean axioms where applicable) in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage (`main.tex`, `arXiv:2409.19546v5`) | Key Declarations |
| --- | --- | --- |
| [`Papers/arxiv_2409_19546.lean`](Papers/arxiv_2409_19546/) | Root export umbrella | Re-exports all 10 submodules |
| [`Defs.lean`](Papers/arxiv_2409_19546/Defs.lean) | Section 2 (SKM iteration, Assumptions 2.1–2.5, $\alpha_{k,n}$, $\tau_n$, Poisson decomposition, $U_n$, $\overline{M}_n$, $\overline{\overline{M}}_n$) | `skmStep`, `alphaProd`, `tauClock`, `sigmaBound`, `skmIterate`, `stationaryOp`, `poissonLift`, `poissonMartingale`, `poissonErr2`, `poissonErr3`, `noiseTracker`, `barSum`, `doubleBarSum`, `skmIterate_sub_noiseTracker_eq_inexactKM` |
| [`LearningRates.lean`](Papers/arxiv_2409_19546/LearningRates.lean) | Lemmas A.2, A.3, B.1, B.2 | `alphaProd_skmStep_mono_left`, `sum_alphaProd_skmStep_sq_le`, `tauClock_skmStep_le_rpow`, `rpow_le_tauClock_skmStep`, `log_le_tauClock_skmStep_one`, `summable_skmStep_*`, `e1_first_moment_le_div_sqrt` |
| [`InexactKMRate.lean`](Papers/arxiv_2409_19546/InexactKMRate.lean) | Lemma A.1, Lemma C.5 | `norm_sub_inexactKM_le_sigmaBound`, `inexactKM_sigmaBound_and_tendsto_fixedPoint`, `sum_skmStep_sigmaBound_tauClock_mul_sqrt_le`, `bravo_combo_sum_le` |
| [`BorkarExtension.lean`](Papers/arxiv_2409_19546/BorkarExtension.lean) | Appendix D (Theorem D.6, Lemma D.7), Lemma B.14 | `borkarIterate`, `HasAsymptoticRateOfChange`, `ae_isKushnerClarkNoise_on_event_finiteDim`, `borkar_extension_thm1`, `borkar_extension_thm2`, `tendsto_borkarIterate_neg_id_ae_zero` |
| [`PoissonBounds.lean`](Papers/arxiv_2409_19546/PoissonBounds.lean) | Section 2 (linear growth of $H$, nonexpansivity of $h$), Lemmas B.3–B.7 | `norm_H_le_const_add`, `stationaryOp_nonexpansive`, `poissonLift_sub_markovLift`, `poissonNoiseDecomp`, `lipschitz_poissonLift`, `norm_skmIterate_le_tauClock`, `isMartingaleDifference_poissonMartingale`, `condExp_norm_poissonMartingale_sq_le`, `integral_norm_poissonMartingale_sq_le` |
| [`MainConvergence.lean`](Papers/arxiv_2409_19546/MainConvergence.lean) | Lemma A.4, Lemmas B.8–B.15, Theorem 2.6 | `lintegral_tendsto_of_monotone`, `tendsto_doubleBarSum_poissonMartingale_ae`, `ae_isBounded_sum_skmStep_poissonMartingale`, `tendsto_noiseTracker_zero_ae`, `main_convergence_result_of_unichain`, `main_convergence_result` |
| [`ConvergenceRate.lean`](Papers/arxiv_2409_19546/ConvergenceRate.lean) | Corollaries C.1–C.3, Lemma C.4, Theorem 3.1 | `integral_barSum_poissonMartingale_le`, `integral_barSum_poissonErr2_le`, `integral_barSum_poissonErr3_le`, `omegaSeq_le`, `conv_rate_tauClock`, `conv_rate_rpow`, `conv_rate_log` |
| [`AverageRewardMDP.lean`](Papers/arxiv_2409_19546/AverageRewardMDP.lean) | Section 4 (Section 4.1 Bellman equation & fixed points, Section 4.2 augmented chain & compact TD update) | `isMDPTransitionKernel_of_isProbDist`, `isUnichain_mdpPolicyTransitionMatrix`, `policyBias_bellman`, `bellmanFixedSet_eq`, `AugEdge`, `augMatrix`, `isIrreducible_augMatrix`, `isAperiodic_augMatrix`, `tdUpdateOp`, `lipschitz_tdUpdateOp`, `avgTDV_eq_skmIterate` |
| [`AverageRewardTD.lean`](Papers/arxiv_2409_19546/AverageRewardTD.lean) | Section 4.2, Theorem 4.2 | `invStep`, `avgRewardMartingaleDiff`, `avgTDJ_sub_policyAverageCost_eq`, `avgTDJ_l2_rate`, `avgTDJ_ae_sublinear`, `integral_norm_avgTDErr_sq_le`, `summable_skmStep_mul_norm_avgTDErr_ae`, `avgRewardTD_convergence` |
| [`ErrataWitnesses.lean`](Papers/arxiv_2409_19546/ErrataWitnesses.lean) | Joint-domain witnesses & boundary-condition counterexamples | `main_convergence_and_rates_joint_nonvacuity`, `borkar_extension_joint_nonvacuity`, `avgRewardTD_joint_nonvacuity`, `erratum_bravo_2_1_missing_zero`, `erratum_avg_td_compact_sign`, `erratum_tau0_boundary` |

## Upstream Carrier Reuse

Transition matrices, stochastic/unichain/fundamental-matrix properties, MDP policy chains and unichain average-reward gain/bias, filtered Markov chains, martingale differences and transforms, global Lipschitz ODE solutions, asymptotic pseudotrajectories, and perturbed Krasnoselskii–Mann iterations are imported directly from `Mathlib`, `TauCeti`, and `PaperLib`:

- `Mathlib.LinearAlgebra.Matrix.Irreducible.Defs` (`Matrix.IsIrreducible`, `Matrix.IsAperiodic`, `Matrix.IsPrimitive`)
- `TauCeti.Probability.MarkovChain.Filtered.Basic` (`TauCeti.Probability.IsMarkovChain`)
- `TauCeti.Analysis.ODE.GlobalSolution` (`ODE.globalSolution`, `hasDerivAt_globalSolution`)
- `PaperLib.Probability.MarkovChain.{FiniteMixing,Unichain,FundamentalMatrix}` (`IsStochasticMatrix`, `IsProbDist`, `Matrix.IsUnichain`, `IsUnichain.deviationMatrix`, `tendsto_cesaro_pow`)
- `PaperLib.Probability.Control.BellmanDuality` (`ProbabilityTheory.IsMDPTransitionKernel`, `ProbabilityTheory.mdpPolicyTransitionMatrix`, `ProbabilityTheory.mdpPolicyCost`)
- `PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost` (`ProbabilityTheory.policyStationary`, `ProbabilityTheory.policyAverageCost`, `ProbabilityTheory.policyBias`, `ProbabilityTheory.IsPolicyPoisson`)
- `PaperLib.Probability.StochasticApproximation.{StepSize,MartingaleDifference,MartingaleNoise,RobbinsSiegmund,Pseudotrajectory,LyapunovLimit}` (`IsMartingaleDifference`, `IsKushnerClarkNoise`, `interpolatedPath`, `isInternallyChainTransitive_aptOmegaLimit`)
- `PaperLib.Optimization.ProximalSplitting.PerturbedKM` (`Optimization.inexactKM`)
- `PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging` (`IsNonexpansiveOn`)

## Formalization Notes

This section records the minor mathematical adjustments made during the Lean 4 formalization of Ethan Blaser and Shangtong Zhang (`arXiv:2409.19546v5`, `main.tex`). Each adjustment is cleanly repaired so that all downstream results in the paper hold without weakening, and the first three are accompanied by formal witness theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`ErrataWitnesses.lean`](Papers/arxiv_2409_19546/ErrataWitnesses.lean).

### 1. Missing `n = 0` hypothesis in Lemma A.1

- **Source statement**: Lemma A.1 (Appendix A) requires `‖T(z_n) - x_0‖ ≤ ζ` only for `n ≥ 1` (`z_0 = x_0`), and concludes the quantitative residual bound for all `n ≥ 1`.
- **Discrepancy**: In the inductive/probabilistic coupling proof (`i = 0` initial state), the bound `‖T(z_0) - z_0‖ ≤ ζ` at `n = 0` is required as well. If `‖T(z_0) - z_0‖ > ζ`, the conclusion fails at `n = 1` even for a 1-Lipschitz contraction on `ℝ`, `e = 0`, and divergent square-summable step sizes `0 < α_k < 1`.
- **Witness theorem**: `Papers.arxiv_2409_19546.erratum_bravo_2_1_missing_zero` exhibits `T(x) = -x` on `ℝ`, `z_0 = 1`, `ζ = 1`, `e = 0`, and `α_1 = 99/100`, `α_{m+2} = 1/(m+3)`: here `z_n ∈ [-49/50, 0]` so `‖T(z_n) - z_0‖ ≤ 1` for all `n ≥ 1`, yet `‖z_1 - T(z_1)‖ = 49/25 > 1 ≥ ζ σ(τ_1)`.
- **Repair**: [`InexactKMRate.lean`](Papers/arxiv_2409_19546/InexactKMRate.lean) includes `j = 0` in the hypothesis `∀ j ≤ n, ‖T (z j) - z 0‖ ≤ ζ` of `Papers.arxiv_2409_19546.norm_sub_inexactKM_le_sigmaBound` and `norm_sub_inexactKM_op_le_sigmaBound`. In the asymptotic "Moreover" clause (`Papers.arxiv_2409_19546.inexactKM_sigmaBound_and_tendsto_fixedPoint`), the constructed `ζ := 2 ‖x_0 - x_*‖ + S` already satisfies `‖T(z_j) - z_0‖ ≤ ζ` for all `j : ℕ` including `j = 0`, so all downstream applications (`main_convergence_result`, `conv_rate_*`) carry through unchanged.

### 2. Sign inversion in compact average-reward TD noise definition (Section 4.2)

- **Source statement**: Section 4.2 defines the tabular average-reward TD value update
  `v_{t+1}(S_t) = v_t(S_t) + α_{t+1} (R_{t+1} - J_t + v_t(S_{t+1}) - v_t(S_t))`,
  and rewrites this in compact SKM form `v_{t+1} = v_t + α_{t+1}(H(v_t, Y_{t+1}) - v_t + ε_{t+1})` with `H` containing `-\bar{J}_π` and `ε_{t+1}(s) ≐ 𝟙{s = S_t}(J_t - \bar{J}_π)`.
- **Discrepancy**: Substituting `H` and `ε_{t+1}` yields `R_{t+1} - \bar{J}_π + (J_t - \bar{J}_π) = R_{t+1} + J_t - 2\bar{J}_π` instead of `R_{t+1} - J_t`. The additive error has the opposite sign.
- **Witness theorem**: `Papers.arxiv_2409_19546.erratum_avg_td_compact_sign` proves on a concrete 2-state irreducible aperiodic MDP (`twoStatePi`, `twoStateTrans`, `twoStateRew`) with `\bar{J}_π = 1/2` and `J_0 = 0, v_0 = 0` that the literal formula `𝟙{s = S_t}(J_t - \bar{J}_π)` gives a different `t = 1` iterate than the tabular average-reward TD update.
- **Repair**: [`AverageRewardMDP.lean`](Papers/arxiv_2409_19546/AverageRewardMDP.lean) defines `Papers.arxiv_2409_19546.avgTDErr` as `𝟙{s = S_t}(\bar{J}_π - J_t)`, giving the exact algebraic identity `Papers.arxiv_2409_19546.avgTDV_eq_skmIterate` while keeping `‖ε_{t+1}‖_∞ = |J_t - \bar{J}_π|` (`norm_avgTDErr_eq`), and proving `Papers.arxiv_2409_19546.avgRewardTD_convergence` (Theorem 4.2).

### 3. Unstated `n ≥ 1` restriction under `τ_0 = 0` (Lemmas B.3, B.5, B.6, B.7 and Corollary C.2)

- **Source statement**: Section 2 defines `τ_n ≐ ∑_{k=1}^n α_k (1 - α_k)`, so `τ_0 = 0`. Nevertheless, Lemmas B.3, B.5, B.6, and B.7 state `C · τ_n` upper bounds without excluding `n = 0`, and the proof of Corollary C.2 writes `τ_0 ≐ 1` when absorbing the `k = 0` term.
- **Discrepancy**: Whenever `x_0 ≠ 0` or the Poisson potential `ν(x_0, ·)` is nonzero, `τ_0 = 0` forces the RHS of the `n = 0` inequalities to `0` while the LHS is strictly positive.
- **Witness theorem**: `Papers.arxiv_2409_19546.erratum_tau0_boundary` proves on the joint-domain 2-state witness `(twoStateP, twoStateH, x_0 = 1, e_1 = 0, b = 1)` that all five literal `n = 0` bounds (`‖x_n‖ ≤ C τ_n`, `‖ν(x_n, y)‖ ≤ ζ τ_n`, `𝔼[‖ν(x_n, y)‖] ≤ C τ_n`, `‖M_{n+1}‖ ≤ ζ τ_n`, and `𝔼[‖M_{n+1}‖^2] ≤ C^2 τ_n^2`) are false.
- **Repair**: [`PoissonBounds.lean`](Papers/arxiv_2409_19546/PoissonBounds.lean), [`MainConvergence.lean`](Papers/arxiv_2409_19546/MainConvergence.lean), and [`ConvergenceRate.lean`](Papers/arxiv_2409_19546/ConvergenceRate.lean) state and prove both the `n ≥ 1` `τ_n` bounds (`norm_skmIterate_le_tauClock`, `norm_poissonLift_skmIterate_le_ae`, `integral_norm_poissonLift_skmIterate_le`, `norm_poissonMartingale_le_ae`, `integral_norm_poissonMartingale_sq_le`, `integral_barSum_poissonMartingale_le`, `integral_barSum_poissonErr2_le`) and the unconditional all-`n` `(1 + τ_n)` bounds (`*_one_add_tauClock`), preserving all downstream convergence and rate theorems.

### 4. Backward-flow interval and index-shift clarifications in Lemma D.7 (Appendix D)

- **Source statement**: Lemma D.7 (Appendix D) introduces the forward ODE trajectory `x_s(t)` for `t ≥ s` and the backward ODE trajectory `y_s(t)` for `t ≤ s` (with `x_s(s) = y_s(s) = \bar{x}(s)`), and states both uniform tracking limits over `t ∈ [s, s + T]`.
- **Clarification**: Since `y_s(t)` is anchored at `s` and solved backward on `t ≤ s`, tracking `y_s(t)` on `[s, s + T]` evaluates `y_s` outside its backward domain; the intended backward-flow interval is `t ∈ [s - T, s]` (equivalently, tracking the shifted backward trajectory `y_{s+T}(t)` over `t ∈ [s, s + T]`). Additionally, the formalization makes explicit the index-shift alignment between the discrete Borkar iterate timestamps and the piecewise-linear interpolation, and uses `‖y_n‖^2` (rather than the minor typographical `‖x_n‖^2`) in the martingale-difference variance assumption of Theorem D.6.
- **Repair**: [`BorkarExtension.lean`](Papers/arxiv_2409_19546/BorkarExtension.lean) proves `Papers.arxiv_2409_19546.borkar_extension_thm1` (and `borkar_extension_thm1_of_lipschitzWith`) with uniform asymptotic tracking for `x_s(t)` on `[s, s + T]`, for `y_{s+T}(t)` on `[s, s + T]`, and for `y_s(t)` on `[s - T, s]`, which cleanly supports `borkar_extension_thm2` (Theorem D.6) and its downstream application `tendsto_noiseTracker_zero_ae` (Lemma B.14).
