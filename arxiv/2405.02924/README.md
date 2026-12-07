# Optimal Sampling for Uncertainty-of-Information Minimization in a Remote Monitoring System

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Optimal Sampling for Uncertainty-of-Information Minimization in a Remote
Monitoring System** by Xiaomeng Chen, Aimin Li, and Shaohua Wu (`arXiv:2405.02924v3`).

## Source & Attribution

* **Title**: Optimal Sampling for Uncertainty-of-Information Minimization in a Remote Monitoring System
* **Authors**: Xiaomeng Chen, Aimin Li, Shaohua Wu (Harbin Institute of Technology, Shenzhen, and Peng Cheng Laboratory, Shenzhen)
* **Copyright**: Copyright © 2024 Xiaomeng Chen, Aimin Li, Shaohua Wu, retained under the Creative Commons Attribution 4.0 International license.
* **Source**: https://arxiv.org/abs/2405.02924 (`arXiv:2405.02924v3`, submitted 2024-05-05, revised 2024-05-17)
* **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical summary at https://creativecommons.org/licenses/by/4.0/ and full legal code at https://creativecommons.org/licenses/by/4.0/legalcode
* **Disclaimer of Warranties**: The original paper is provided by its authors "as-is" and "as-available" without warranties or representations of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2405_02924.lean` and `Papers/arxiv_2405_02924/*.lean`, together with `README.md`, constitute an AI-generated formalization adapted from `arXiv:2405.02924v3` that translates the paper's mathematical definitions, equations, lemmas, corollaries, and theorems into formally verified Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled mathematical definitions, equations, lemmas, corollaries,
algorithms, and theorems in Sections II–V and Appendices A–D of `arXiv:2405.02924v3` inside
`namespace Papers.arxiv_2405_02924`:

1. **Binary Markov Source, $n$-Step Transition Matrix, and UoI Formulation (Section II)**:
   - Standing Markov source parameter constraints $0 < p \le q < 1$, $p + q \ne 1$
     (`Papers.arxiv_2405_02924.IsValidMarkovSource`) with concrete instances for both simulation
     regimes in Section V (`isValidMarkovSource_fig1` with $p = 0.05, q = 0.2$, and
     `isValidMarkovSource_fig3` with $p = 0.7, q = 0.95$).
   - One-step transition matrix $\mathbf{P}$ (`transitionMatrix`, Eq. (1)), closed-form $n$-step
     transition matrix power $\mathbf{P}^n$ (`transitionMatrix_pow`, Eq. (2)), and path-space
     realization as a Markov kernel (`binaryMarkovKernel`) and chain law (`binaryMarkovChainLaw`)
     backed by `TauCeti.Probability.markovChainLaw`.
   - Packet sampling times $G_i$, reception times $R_i = G_i + Y_i$, waiting times
     $Z_{i+1} = G_{i+1} - R_i$, and bijection between valid sampling-time and waiting-time
     policies (`existsUnique_waitingTime_iff`).
   - Base-2 binary Shannon entropy `binaryEntropy` backed by Mathlib's `Real.binEntropy`,
     conditional state entropy `condStateEntropy`, and piecewise UoI equivalence
     `condStateEntropy_eq_uoiAtAge` (Eqs. (4), (5), and (6)).

2. **Belief State Evolution and Equilibrium Limit (Section III-A & Appendix A)**:
   - Belief state $\Omega(t)$ (`beliefAtAge`, Eq. (9)), reachable belief set `reachableBeliefs`,
     and path-space conditioning identity `binaryMarkovChainLaw_cond_eval_one`.
   - **Lemma 1** (Eq. (10), Appendix A): closed-form $k$-step belief evolution $\tau^k(\omega)$
     (`beliefEvol`, `markov_belief_update_eq_beliefEvol`, `iterate_beliefStep_eq_beliefEvol`,
     `beliefEvol_add`).
   - **Corollary 1**: convergence $\tau^k(\omega) \to \omega^* = p / (p + q)$ (equilibrium belief
     Eq. (11), `tendsto_beliefEvol_equilibriumBelief`), with monotone behavior for $p + q < 1$ and
     alternating oscillation for $p + q > 1$.
   - Belief-entropy representation $U(t) = H(\Omega(t))$
     (`condStateEntropy_eq_binaryEntropy_beliefAtAge`, Eqs. (12)–(13)).

3. **Optimal Sampling Policy, SMDP-to-MDP Reduction, RVI, and `Bisec-RVI` (Section III-B, Appendices B & D)**:
   - Random transmission delay distributions on `PMF ℕ` (`IsValidDelayPMF`, `expectedDelay`,
     `diracDelayPMF`, `twoPointDelayPMF`), epoch cost functionals (`epochExpectedUoI`,
     `epochExpectedDuration`, `stageCost`), and uniform linear coercivity
     (`stageCost_linear_lower_bound`).
   - Slot-to-epoch renewal-reward averaging (`tendsto_slotAvg_of_epochAvg`,
     `tendsto_expectedSlotAvg_of_bounded`, Eq. (32) in Appendix B), stationary and non-stationary
     policy evaluation (`policyLongRunAvgUoI`, `strategyAvgUoI`), and Bellman telescoping bounds
     (`bellman_telescope_le`, `liminf_strategyAvgUoI_ge_of_bellman`).
   - **Theorem 1 (repaired)** (Eqs. (14)–(15), Eq. (18), Appendix B): exact 1D scalar contraction
     on the post-delay value span (`contractingWith_smdpSpanMap`), existence of bounded solutions
     to the unanchored MDP Bellman equation (`satisfiesUnanchoredMDPBellman_smdpRelVal`, Eq. (38)),
     $p$-anchored RVI equations (`satisfiesAnchoredRVI_smdpAnchoredRelVal`, Eqs. (39)–(40)),
     constructive convergence of Relative Value Iteration (`tendsto_rviGainEst`,
     `tendsto_rviStep_iterate`), SMDP-to-RVI equivalence (`theorem1_smdp_iff_anchoredRVI`), and
     global optimality of the stationary greedy policy `smdpOptPolicy` over all finite-mean
     non-stationary Markov strategies (`theorem1_repaired_bellman`,
     `theorem1_repaired_global_optimality`) for arbitrary finite-mean delay distributions $\nu$
     and unbounded waiting times $Z \in \mathbb{N}$ (see `## Formalization Notes` below regarding
     the transition-exponent repair).
   - **Lemma 2** (Appendix D): Dinkelbach nonlinear fractional programming equivalences
     (`dinkelbach_{lt,le,gt,ge,eq_zero}_iff`, `existsUnique_dinkelbachG_eq_zero`, linked to
     `Optimization.Dinkelbach.dinkelbachValue`, and instantiated for the SMDP gain in
     `smdpDinkelbach_{lt,le,gt,ge,eq_zero}_iff` and `existsUnique_smdpGain_eq_zero`).
   - **Algorithm 1 (`Bisec-RVI`)**: geometric $(1/2)^{n+1}$ convergence of bisection
     (`abs_bisecApprox_sub_smdpOptAvgUoI_le`, `tendsto_bisecApprox_smdpOptAvgUoI`).

4. **Sub-Optimal Index-Based Threshold Policy & Section V Criterion (Sections IV–V & Appendix C)**:
   - Uniform large-delay convergence $\tau^{Z + y}(\omega) \to \omega^*$
     (`abs_beliefEvol_add_sub_equilibriumBelief_le`, `tendsto_beliefEvol_add_equilibriumBelief`,
     Eq. (19)).
   - Belief-state index function $\eta(\omega)$ (`indexFunc`, Eq. (21)) and threshold
     characterization (`le_indexFunc_iff_sum_sub_nonneg`, Eqs. (52)–(53) in Appendix C).
   - **Theorem 2** (Eqs. (22)–(24), Appendix C): finite existence and uniqueness of the threshold
     wait `indexThresholdWait` for all $\beta < H(\omega^*)$, strict decrease, concavity,
     continuity, and unique root $\beta_\psi = \bar{p}_{\mathrm{nopt}} \in (0, H(\omega^*))$
     (`existsUnique_indexNetObj_eq_zero`), exact solution `indexRelVal` of the large-delay SMDP
     Bellman equation (`theorem2_bellman_optimality`, Eq. (24)), stationary Bellman cancellation
     (`stationaryPostDelayExpect_indexEpochCost_eq_zero`, Eq. (23) and Eq. (61) in Appendix C),
     and global optimality over all finite-mean non-stationary strategies under the large-delay
     regime (`indexOptAvgUoI_le_largeDelayAvg`, `tendsto_largeDelayAvgUoI_indexPolicy`) (see
     `## Formalization Notes` below regarding Appendix C proof steps).
   - **Algorithm 2 (`Bisec-index`)**: geometric $(1/2)^{n+1}$ convergence
     (`abs_bisecApprox_sub_indexOptAvgUoI_le`, `tendsto_bisecApprox_indexOptAvgUoI`).
   - Section V: exact zero-wait watershed criterion (`isIndexThresholdWait_zero_iff`,
     `indexPolicy_eq_zeroWait_iff`). The empirical simulation curves comparing average UoI and AoI
     in Figs. 2–3 are numerical plots rather than formal theorems; the simulation parameters and
     two-point delay law are formalized as `isValidMarkovSource_fig1`, `isValidMarkovSource_fig3`,
     and `twoPointDelayPMF`.

## Module Structure

| Module | Paper Sections | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2405_02924/SystemModel.lean` | Sections II, III-A, Appendix A | Binary Markov source, $\mathbf{P}^n$, `TauCeti.Probability.markovChainLaw` realization, sampling/reception kinematics, `Real.binEntropy`-backed binary entropy, UoI formula, Lemma 1, Corollary 1, and $U(t) = H(\Omega(t))$. |
| `Papers/arxiv_2405_02924/DelayAndCosts.lean` | Sections II–IV, Appendix B | Random delay PMFs (`IsValidDelayPMF`, `diracDelayPMF`, `twoPointDelayPMF`), epoch UoI/duration/stage cost, uniform exponential entropy convergence, and linear coercivity. |
| `Papers/arxiv_2405_02924/BellmanEquations.lean` | Section III-B, Appendix B | Stationary post-delay expectation, zero-wait baseline, repaired and literal-paper continuation functionals, unanchored MDP / anchored RVI / SMDP Bellman predicates, and SMDP-to-RVI equivalence. |
| `Papers/arxiv_2405_02924/DinkelbachBisection.lean` | Section III-B, Appendix D | General Dinkelbach fractional programming (Lemma 2, linked to `PaperLib.Optimization.DinkelbachFractional.Basic`) and interval-halving bisection convergence. |
| `Papers/arxiv_2405_02924/PolicyEvaluation.lean` | Section III-B, Appendix B | Stationary and non-stationary Markov policy evaluation, Bellman telescoping verification bounds, and slot-to-epoch renewal-reward averaging (Eq. (32) in Appendix B). |
| `Papers/arxiv_2405_02924/Theorem1Errata.lean` | Section III-B, Appendices B & C | Formal counterexamples to the literal-paper Theorem 1 transition exponent and three proof steps in Appendix C. |
| `Papers/arxiv_2405_02924/OptimalPolicy.lean` | Section III-B, Appendices B & D | Repaired Theorem 1 existence and global optimality via 1D scalar contraction, constructive RVI convergence, Dinkelbach root, Algorithm 1 (`Bisec-RVI`) convergence, exact Fig. 3 unit-delay optimality, and non-vacuity witness. |
| `Papers/arxiv_2405_02924/IndexPolicy.lean` | Sections IV–V, Appendix C | Large-delay convergence, index function $\eta(\omega)$, Theorem 2 (untruncated index threshold policy, unique root, Bellman and long-run optimality), Algorithm 2 (`Bisec-index`), Section V zero-wait criterion, and non-vacuity witness. |
| `Papers/arxiv_2405_02924.lean` | All sections | Top-level paper umbrella module re-exporting all eight submodules. |

## Formalization Notes

Two repairable mathematical slips were identified in `arXiv:2405.02924v3` during formal
verification; both are documented with explicit counterexample theorems (under standard Lean
axioms) in `Papers/arxiv_2405_02924/Theorem1Errata.lean` and repaired cleanly with full proofs of
all downstream results:

1. **Theorem 1 and Appendix B transition-exponent shift** (Theorem 1, Eqs. (17)–(18), and
   Appendix B, `arXiv:2405.02924v3`):
   - At reception time $R_{i+1} = G_{i+1} + Y_{i+1}$, the post-reception belief state is
     $1 - q^{(Y_{i+1})}$ when the sampled state $S(G_{i+1}) = 1$ and $p^{(Y_{i+1})}$ when
     $S(G_{i+1}) = 0$. Given $\Omega(R_i) = \omega$ and waiting time $Z_{i+1} = G_{i+1} - R_i$,
     the probability $\mathbb{P}[S(G_{i+1}) = 1 \mid \Omega(R_i) = \omega]$ is
     $\tau^{Z_{i+1}}(\omega)$, whereas the paper writes $\tau^{Z_{i+1}+Y_{i+1}}(\omega)$ (which
     is $\mathbb{P}[S(R_{i+1}) = 1 \mid \Omega(R_i) = \omega]$; see
     `Papers.arxiv_2405_02924.binaryMarkovChainLaw_samplingTime_vs_receptionTime`).
   - On the paper's Fig. 3 Markov source ($p = 7/10$, $q = 19/20$) under deterministic unit delay
     $\nu = \delta_1$, the true optimal average UoI is `Papers.arxiv_2405_02924.pOpt_fig3_unit`
     (verified by `Papers.arxiv_2405_02924.smdpOptAvgUoI_fig3_unit`). Under the literal-paper
     Bellman equation `SatisfiesPaperSMDPBellman`, every solution `(pPaper, Vstar)` satisfies
     `pPaper < pOpt_fig3_unit` (`Papers.arxiv_2405_02924.theorem1_paperBellman_lt_opt`), so no
     solution exists at the true optimal average UoI
     (`Papers.arxiv_2405_02924.theorem1_paperBellman_not_exists_at_opt`).
   - Replacing $\tau^{Z_{i+1}+Y_{i+1}}(\omega)$ by $\tau^{Z_{i+1}}(\omega)$ yields the sharp
     repaired Bellman equation (`SatisfiesSMDPBellman`, `SatisfiesAnchoredRVI`), whose existence,
     RVI convergence, Dinkelbach root characterization, global optimality over all finite-mean
     non-stationary Markov strategies, and Algorithm 1 (`Bisec-RVI`) convergence are proved in
     `Papers/arxiv_2405_02924/OptimalPolicy.lean` (`theorem1_repaired_bellman`,
     `theorem1_repaired_global_optimality`, `tendsto_rviGainEst`,
     `tendsto_bisecApprox_smdpOptAvgUoI`) for every valid Markov source and arbitrary finite-mean
     delay distribution $\nu$.

2. **Appendix C intermediate proof steps for Theorem 2** (Appendix C, including Eq. (63),
   `arXiv:2405.02924v3`):
   - *Initial-belief index shift* (Appendix C, expression for $\Omega(R_i(\beta_\psi))$): writing
     $\Omega(R_i) = \tau^{Y_i}(\omega_0)$ with $\omega_0 \in \{p, 1 - q\}$ produces $p^{(Y_i + 1)}$
     and $1 - q^{(Y_i + 1)}$ rather than $p^{(Y_i)}$ and $1 - q^{(Y_i)}$ (which correspond to
     $\omega_0 \in \{0, 1\}$; proved in
     `Papers.arxiv_2405_02924.appendixC_initial_belief_shift_erratum`).
   - *Infimum–expectation exchange* (Appendix C, Eq. (63)): pulling $\inf_{\mu \in \mathbb{N}}$
     outside the stationary post-delay expectation yields a strictly larger quantity at $p = 7/10$,
     $q = 19/20$, $\nu = \delta_1$, $\beta = 17/20$
     (`Papers.arxiv_2405_02924.appendixC_inf_expect_swap_erratum`).
   - *Limit as $\beta_\psi \to -\infty$* (Appendix C, limit following Eq. (63)): because $\mu = 0$
     gives an empty sum equal to $0$ and every summand is nonnegative for $\beta \le 0$, the
     infimum over $\mu \in \mathbb{N}$ in Eq. (63) is identically $0$ for $\beta \le 0$ and
     therefore tends to $0$ rather than $+\infty$ as $\beta \to -\infty$
     (`Papers.arxiv_2405_02924.appendixC_neg_infty_limit_erratum`).
   - Theorem 2 itself holds as stated for all valid Markov sources and finite-mean delay
     distributions $\nu$, and is proved directly in `Papers/arxiv_2405_02924/IndexPolicy.lean`
     by working on the exact domain $\beta < H(\omega^*)$ where finite threshold waits exist
     uniformly (`existsUnique_indexNetObj_eq_zero`, `theorem2_bellman_optimality`,
     `indexOptAvgUoI_le_largeDelayAvg`, `tendsto_largeDelayAvgUoI_indexPolicy`,
     `tendsto_bisecApprox_indexOptAvgUoI`).
