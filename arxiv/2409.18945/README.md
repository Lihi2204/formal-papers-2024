# Mean-Field Control Barrier Functions: A Framework for Real-Time Swarm Control

Complete Lean 4 formalization of the mathematical definitions, propositions, and theorems in Samy Wu Fung and Levon Nurbekyan, *Mean-Field Control Barrier Functions: A Framework for Real-Time Swarm Control* (`arXiv:2409.18945v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None. Every formalizable mathematical definition, proposition, and theorem in the compiled source `main_v1.tex` (`arXiv:2409.18945v1`) is formalized as stated under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Mean-Field Control Barrier Functions: A Framework for Real-Time Swarm Control*
- **Author(s)**: Samy Wu Fung, Levon Nurbekyan
- **Copyright**: Copyright © 2024 Samy Wu Fung, Levon Nurbekyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.18945 (`arXiv:2409.18945v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Formulated directly on `EuclideanSpace ℝ (Fin d)`, `MeasureTheory.ProbabilityMeasure`, `RKHS`, `TauCeti.IsContinuityEquation`, `TauCeti.PDE.IsClassicalContinuityEquation`, `TauCeti.PDE.spatialDiv`, `TauCeti.PDE.spatialGrad`, and `ODE.IsVectorControlBarrier` / `ODE.cbfInputSet`.
- **Empirical experiments**: Section IV numerical simulation plots (Figures 1–5) are empirical illustrations rather than formal theorem statements; the exact mathematical results underlying Section IV—the equivalence between the $L^2(\rho)$ tracking objective and the discrete $\ell_2$ norm on empirical Dirac measures, the control-affine representation of double integrator dynamics, and joint satisfiability of the swarm avoidance conditions—are formalized in `SwarmMMD.lean`.

## Module Overview

- [`Papers/arxiv_2409_18945.lean`](Papers/arxiv_2409_18945/): Root umbrella importing all paper modules.
- [`Papers/arxiv_2409_18945/Defs.lean`](Papers/arxiv_2409_18945/Defs.lean): Extended class-$\mathcal{K}$ comparison functions (`IsBarrierComparisonFn`, `IsContinuousBarrierComparisonFn`), single-agent and multi-agent control barrier sets (`singleAgentCbfSet`, `pairwiseAvoidanceBarrier`, `multiAgentCbfSet`), measure-valued and density-valued continuity equation pairings (`HasWeakContinuityPairing`, `HasDensityContinuityPairing`), mean-field control barrier safe policy sets (`mfCbfSafePolicySet`, `mfCbfDensitySafePolicySet`, `admissibleMfCbfPolicySet`), and optimal tracking control (`mfCbfTrackingCost`, `IsMfCbfOptimalPolicy`).
- [`Papers/arxiv_2409_18945/Invariance.lean`](Papers/arxiv_2409_18945/Invariance.lean): Scalar barrier comparison differential inequality (`omega_nonneg_of_hasDerivAt_ge_neg_comp`, `mfCbf_barrier_nonneg`) with sharpness counterexamples (`not_omega_nonneg_of_neg_init`, `not_omega_nonneg_of_alpha_zero_ne`), single-agent forward invariance (`singleAgentCbf_traj_nonneg`), compactly supported divergence integration by parts on $\mathbb{R}^d$ (`integral_spatialDiv_eq_zero_of_hasCompactSupport`, `integral_mul_spatialDiv_eq_neg_integral_inner_spatialGrad`), mean-field control barrier forward invariance (`mfCbf_condition_iff_mem_safePolicySet`, `mfCbf_density_condition_iff_mem_safePolicySet`, `mfCbf_safe_of_policy_mem_safePolicySet`), and half-space / convexity structure for control-affine systems (`mem_mfCbfSafePolicySet_controlAffine_iff`, `convex_mfCbfSafePolicySet_controlAffine`, `convex_admissibleMfCbfPolicySet_controlAffine`).
- [`Papers/arxiv_2409_18945/SwarmMMD.lean`](Papers/arxiv_2409_18945/SwarmMMD.lean): Squared Maximum Mean Discrepancy (`mmdSq`, `mmdSqDensity`), RKHS nonnegativity (`mmdSq_nonneg_of_rkhs`), first variations (`mmdFirstVar`, `hasDerivAt_mmdSqDensity_left`, `hasDerivAt_mmdSqDensity_right`), swarm avoidance and swarm tracking mean-field control barrier functions (`swarmAvoidanceBarrier`, `swarmTrackingBarrier`, `swarmAvoidanceDensityBarrier`, `swarmTrackingDensityBarrier`, `swarmAvoidance_guaranteed_separation`, `swarmTracking_guaranteed_proximity`), empirical Dirac swarm equivalence (`empiricalSwarmMeasure`, `mfCbfTrackingCost_empiricalSwarmMeasure`), double integrator control-affine form (`doubleIntegratorDynamics_eq_controlAffine`), and joint non-vacuity (`swarmAvoidance_joint_nonvacuous`).
