# Mutation-Bias Learning in Games (`arXiv:2405.18190v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, learning-rule specifications, remarks, propositions, theorems, corollaries, proofs, and benchmark game equilibrium and Jacobian analyses from Bauer, West, Alonso, and Broom (`arXiv:2405.18190v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Mutation-Bias Learning in Games*
- **Author(s)**: Johann Bauer, Sheldon West, Eduardo Alonso, Mark Broom
- **Copyright**: Copyright © 2024 Johann Bauer, Sheldon West, Eduardo Alonso, Mark Broom (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.18190 (`arXiv:2405.18190v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2405.18190v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All main definitions, propositions, theorems, corollaries, and benchmark game analyses in `arXiv:2405.18190v1` are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Minor formalization generalizations are:

- In **Theorem A.1** (`norman_theorem`), the unused covariance conditions `(a.3)` and `(b.4)` are omitted from the general theorem statement because part (C) of Norman's theorem is omitted in the paper; `NormanApplication.lean` still verifies both `(a.3)` (`mblDPU_smallStepCov_eq`) and `(b.4)` (`mblDPU_cov_lipschitz`) for MBL-DPU.
- In **Proposition 3.1** (`prop_mbl_rmd`, `prop_mbl_rmd_euclid`), the mutation parameters are generalized from $M_i > 0$ and interior $c$ to $M_i \ge 0$ and $c \in \mathcal{D}$, with payoff nonnegativity $r_i \ge 0$ stated explicitly (justified by `exists_nonneg_payoff_shift` and shift invariance in `Defs.lean`).

## Scope & Module Structure

All paper-specific declarations reside inside `namespace Papers.arxiv_2405_18190` and are stated on canonical `Convexity.StdSimplex`, `GameTheory`, `EuclideanSpace`, `ProbabilityTheory.Kernel`, and `TauCeti.Probability.markovChainLaw` carriers, building on general replicator–mutator dynamics (`PaperLib.Optimization.GameTheory.ReplicatorMutator.{Defs,Flow,GlobalStability}`) and Norman's small-step Markov ODE approximation theory (`PaperLib.Probability.MarkovChain.SmallStep.{Defs,Flow,NormanVariance,NormanODE,UniformReachability,BushMosteller}`).

Empirical trajectory and standard-deviation plots in Section 4 and Appendix B comparing numerical simulation runs of MBL-DPU, MBL-LC, FAQ-learning, and WoLF-PHC are non-theorem experimental illustrations outside formal theorem scope; every mathematical definition, algebraic identity, game specification, equilibrium characterization, Jacobian eigenvalue instability, and convergence result in the compiled TeX source (`article_arxiv.tex`, `arXiv:2405.18190v1`) is formalized:

1. **[`Defs.lean`](Papers/arxiv_2405_18190/Defs.lean)** — Preliminaries, Algorithms, and Markov Kernels (Sections 2–3, Appendix A.2):
   - Strict mixed Nash equilibria (`IsStrictMixedNashEquilibrium`), $\varepsilon$-equilibria (`IsEpsilonEquilibrium`), and the Remark in Section 2 proving that every replicator–mutator equilibrium with $0 < M_i \le \varepsilon$ and interior mutation target $c$ is an $\varepsilon$-equilibrium (`isEpsilonEquilibrium_of_isRMDEquilibrium`).
   - Existence of nonnegative payoff shifts on finite games (`exists_nonneg_payoff_shift`) and invariance of mixed/strict Nash equilibria, replicator–mutator vector fields and flows, global asymptotic stability, and attracting mutation limits under player-dependent constant payoff shifts (Section 3).
   - **Algorithm 1 (MBL-DPU)** and **Equation (A.1)**: rescaled increment `mblDPUIncrement`, direct policy update `mblDPUStep`, reduction to Cross learning at $M = 0$ (`mblDPUStep_zero_mutation`), simplex invariance under $\theta (C + \overline{M}) \le 1$ (`mblDPUStep_mem_jointSimplex`), and the induced Markov transition kernels `mblDPUKernel` and `mblDPUKernelEuclid`.
   - **Algorithm 2 (MBL-LC)** and modified-payoff equivalence (Section 3): Boltzmann softmax policies (`boltzmannPolicy`), action-value updates (`mblLCQDelta`, `mblLCQUpdate`), effective modified payoffs (`mblLCEffectivePayoff`), and the exact policy-update equivalence (`boltzmannPolicy_update_eq_modified_cross`, `boltzmannPolicy_mblLCQUpdate_eq_modified_cross`).

2. **[`NormanApplication.lean`](Papers/arxiv_2405_18190/NormanApplication.lean)** — Norman's Small-Step Theorem and Finite-Horizon Convergence (Section 3, Appendix A.1–A.2):
   - **Theorem A.1** and **Remark A.2**: `norman_theorem` (parts (A) and (B), generalized by omitting the unused covariance assumptions `(a.3)` and `(b.4)` since part (C) is omitted in the paper) and `norman_approx_in_prob` (uniform convergence in probability along `𝓝[J] 0` as $n_\theta \theta \to T$).
   - **Proposition A.3**: exact $\theta$-independent drift (`mblDPU_smallStepDrift_eq`) and covariance (`mblDPU_smallStepCov_eq`), smoothness and Lipschitz regularity of drift derivatives and covariance (`contDiff_rmdFieldEuclid`, `mblDPU_drift_norman_b`, `contDiff_mblDPUCovEuclid`, `mblDPU_cov_lipschitz`), uniform third-moment bound (`mblDPU_norman_c`), flow conjugation (`normanFlow_rmdFieldEuclid_eq_rmdFlow`), and MBL-DPU small-step approximation (`prop_mbl_dpu_conv`).
   - **Proposition 3.1**: uniform finite-horizon convergence in probability of MBL-DPU to the replicator–mutator ODE flow in both product sup norm and Euclidean norm (`prop_mbl_rmd`, `prop_mbl_rmd_euclid`, `prop_mbl_rmd_of_bounds`, `mbl_dpu_uniform_approx_of_stepInterval`).

3. **[`Convergence.lean`](Papers/arxiv_2405_18190/Convergence.lean)** — Finite-Time Hitting, Recurrence, and Attracting Mutation Limits (Sections 2–3, Appendix A.2):
   - $\varepsilon$-best-responses (`IsEpsilonBestResponse`), equivalence with `GameTheory.IsEpsNashEquilibriumOn` (`isEpsilonEquilibrium_ofStdSimplex_iff_isEpsNashEquilibriumOn`), rational and $\varepsilon$-rational learning trajectories and processes (`IsEpsilonRationalTrajectory`, `IsRationalTrajectory`, `IsEpsilonRationalProcess`, `IsRationalProcess`), zero-mutation reduction (`rmdField_zero_mutation`), and positive time-rescaling absorbing $\tau^{-1}$ into $M$ (`rmdField_smul_fitness_eq`, `isRMDEquilibrium_smul_fitness_iff`, `rmdFlow_smul_fitness_eq`).
   - Filter-unrestricted right-hand limits as $\theta \to 0^+$ (`prop_mbl_rmd_nhdsGT`, `prop_mbl_rmd_euclid_nhdsGT`) and the Remark in Section 3 proving high-probability neighborhood reachability from the basin of attraction of an asymptotically stable mutation equilibrium (`mbl_dpu_reach_nhds_of_isRMDAsympStable`).
   - **Proposition A.4**: uniform compactness-based flow trapping (`exists_uniform_time_rmdFlow_mem_ball_of_isRMDGloballyAsympStable`), uniform multi-step ball reachability (`exists_uniform_mblDPU_reach_ball`), and almost-sure finite-time hitting (`prop_finite_time_of_stepInterval`, `prop_finite_time`).
   - **Corollary A.5**: almost-sure infinitely-often visitation of any open neighborhood of a globally asymptotically stable RMD equilibrium (`cor_infinite_visits_of_stepInterval`, `cor_infinite_visits`).
   - **Proposition 3.2**: almost-sure finite-time hitting and infinitely-often visitation of any neighborhood of an attracting mutation limit (`prop_mbl_attracting`, `prop_mbl_attracting_open`), end-to-end specialization to two-player shifted zero-sum games with a unique interior Nash equilibrium (`mbl_dpu_visits_of_unique_interior_nash_twoPlayerShiftedZeroSum`), and concrete instantiations on shifted Matching Pennies and `RPS-3`.

4. **[`Games.lean`](Papers/arxiv_2405_18190/Games.lean)** — Benchmark Games and Equilibrium Separation (Section 2, Section 4, Appendix B):
   - Prisoner's Dilemma (`pdPayoff`, Appendix B): strict unique boundary Nash equilibrium and concrete witnesses (`exists_isRMDEquilibrium_not_isMixedNashEquilibrium_pd`, `exists_isRMDEquilibrium_not_isMixedNashEquilibrium`) showing that mutation equilibria are $\varepsilon$-equilibria distinct from Nash equilibria.
   - Asymmetric Matching Pennies (`mpPayoff`, `mpShiftedPayoff`, Appendix B), `RPS-3` (`rps3Payoff`, `rps3ShiftedPayoff`, Appendix B), Three-Player Matching Pennies (`threeMPPayoff`, Appendix B, Table 1), and a concrete MBL-LC update (`boltzmannPolicy_mblLCQUpdate_mpShiftedPayoff`).

5. **[`HigherRPS.lean`](Papers/arxiv_2405_18190/HigherRPS.lean)** — Higher-Action `RPS-5`, `RPS-9`, and `3MP` Jacobian Instability (Sections 4–5, Appendix B):
   - Five-action and nine-action Rock-Paper-Scissors (`rps5Payoff`, `rps9Payoff`, Appendix B): exact interior Nash equilibria (`rps5Nash`, `rps9Nash`), Nash uniqueness, globally attracting mutation limits, and end-to-end MBL-DPU almost-sure finite-time hitting and infinite visitation (`mbl_dpu_rps5Shifted_visits_nash_infinitely_often`, `mbl_dpu_rps9Shifted_visits_nash_infinitely_often`).
   - Three-Player Matching Pennies Jacobian analysis (Section 5 and Appendix B): RMD equilibrium at the uniform center (`isRMDEquilibrium_uniform_threeMPPayoff`), exact Fréchet derivative `threeMPJacobian` (`hasFDerivAt_rmdField_threeMPPayoff_uniform`), and the two-dimensional simplex-tangent eigenplane with complex-conjugate eigenvalues $(1/2 - M) \pm i\sqrt{3}/2$ of strictly positive real part for $M < 1/2$ (`threeMP_jacobian_eigenplane_pos_real_part`).

6. **[`../arxiv_2405_18190.lean`](Papers/arxiv_2405_18190/)** — root re-export module `Papers.arxiv_2405_18190`.
