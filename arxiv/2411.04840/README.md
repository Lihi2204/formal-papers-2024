# Localized KBO with Genetic Dynamics for Multi-Modal Optimization (`arXiv:2411.04840v1`)

Lean 4 formalization of Federica Ferrarese and Claudia Totzeck, *Localized KBO with genetic dynamics for multi-modal optimization* (`arXiv:2411.04840v1`, submitted November 7, 2024), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2411_04840`.

## Formalization Notes

1. **Missing logarithm in the Laplace principle display (Section 2.1, Equation (2.7))**:
   - **Compiled statement**: Equation (2.7) states
     $$\lim_{\alpha \to \infty} \left(-\frac{1}{\alpha} \int_{\mathbb{R}^d} e^{-\alpha \mathcal{E}(x)} g(x, t)\,dx\right) = \inf_{x \in \mathrm{supp}\,g(x, t)} \mathcal{E}(x),$$
     omitting $\log$ before the integral $\int_{\mathbb{R}^d} e^{-\alpha \mathcal{E}(x)} g(x, t)\,dx$.
   - **Counterexamples**: On the uniform hypercube probability density $g = 20^{-d}\mathbf{1}_{[-10,10]^d}$ (`uniformCubeDensity d` in [`DiffusionAndInteractions.lean`](Papers/arxiv_2411_04840/DiffusionAndInteractions.lean)):
     - For the smooth coercive objective $\mathcal{E}(x) = \|x\|^2 + 1$ with $\inf_{x \in \mathrm{supp}\,g} \mathcal{E}(x) = 1$ (`sInf_norm_sq_add_one_support_uniformCubeDensity`), the unlogged limit equals $0 \neq 1$ (`tendsto_unlogged_laplace_norm_sq_add_one_zero`, `not_tendsto_unlogged_laplace_norm_sq_add_one`).
     - For the dimension-normalized Rastrigin objective $R(x) = \frac{1}{d}\sum_{i=1}^d (x_i^2 - 10\cos(2\pi x_i))$ ($d \ge 1$) with $\inf_{x \in \mathrm{supp}\,g} R(x) = -10$ (`sInf_rastriginNormalized_support_uniformCubeDensity`), the unlogged expression diverges to $-\infty$ rather than converging to $-10$ (`tendsto_unlogged_laplace_rastriginNormalized_atBot`, `not_tendsto_unlogged_laplace_rastriginNormalized`).
   - **Formalized statement**: Restoring $\log$ inside the limit yields
     $$\lim_{\alpha \to \infty} \left(-\frac{1}{\alpha} \log \int_{\mathbb{R}^d} e^{-\alpha \mathcal{E}(x)} g(x, t)\,dx\right) = \inf_{x \in \overline{\mathrm{supp}\,g}} \mathcal{E}(x),$$
     proved in `tendsto_neg_inv_mul_log_integral_gibbs_of_isMinOn` and `tendsto_neg_inv_mul_log_integral_gibbs` in [`LocalizedModel.lean`](Papers/arxiv_2411_04840/LocalizedModel.lean) (and in full measure-theoretic generality in `Optimization.tendsto_neg_inv_mul_log_gibbsPartition`).

2. **Integration domain notation in the subpopulation mass master equation (Section 4, Equation (4.3))**:
   - **Compiled statement**: Equation (4.3) writes $\frac{d}{dt}\rho_\lambda(t) = \int_{\mathbb{R}^{2d}} \mathcal{T}_\lambda[f](x, t)\,dx$ where $x \in \mathbb{R}^d$ and $\rho_\lambda(t) = \int_{\mathbb{R}^d} f_\lambda(x, t)\,dx$.
   - **Formalization note**: The spatial integral is over $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), formalized in `integral_labelTransitionOp_false_eq_sub`, `integral_labelTransitionOp_true_eq_sub`, and `hasDerivAt_total_mass_zero_of_master` in [`LabelSwitching.lean`](Papers/arxiv_2411_04840/LabelSwitching.lean).

## Source & Attribution

- **Title**: *Localized KBO with genetic dynamics for multi-modal optimization*
- **Author(s)**: Federica Ferrarese, Claudia Totzeck
- **Copyright**: Copyright © 2024 Federica Ferrarese, Claudia Totzeck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.04840 (`arXiv:2411.04840`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors is implied.

## Scope & Mathematical Coverage

All analytical, measure-theoretic, kinetic, algorithmic, and benchmark definitions and proofs from Sections 1–6 of `arXiv:2411.04840v1` are formalized on `EuclideanSpace ℝ (Fin d)` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with supporting reusable consensus-based optimization and benchmark landscape theory in `PaperLib.Optimization.ConsensusBased.LaplacePrinciple` and `PaperLib.Optimization.ConsensusBased.Benchmarks`. Empirical Monte Carlo simulation plots (Figures 3–7) are outside theorem-proving scope, while the exact mathematical definitions and structural properties of the underlying multi-modal test landscapes, success criteria, and polarized CBO comparison model are fully formalized.

## Module Map

- [`Papers/arxiv_2411_04840.lean`](Papers/arxiv_2411_04840/): Root umbrella re-exporting all formalization modules.
- [`Papers/arxiv_2411_04840/LocalizedModel.lean`](Papers/arxiv_2411_04840/LocalizedModel.lean): Sections 1–2.1 (`labelVal`, `gkboBinaryUpdate`, `subpopMass`, `normalizedSubpopDensity`, `totalPopDensity`, `closedLeaderCluster`, tie-broken `leaderCluster`, `leaderClusterIdx`, `densityMeasure`, `clusterConsensus`, `localizedConsensus`, Voronoi cell invariance, single-cluster reduction, asymptotic cluster convergence, and the repaired logarithmic Laplace principle).
- [`Papers/arxiv_2411_04840/DiffusionAndInteractions.lean`](Papers/arxiv_2411_04840/DiffusionAndInteractions.lean): Section 2.1 (`isotropicDiffusion`, `anisotropicDiffusion`, `nearestLeaderBall`, `localizedBinaryUpdate`, follower/leader regimes, deterministic contraction, distance-proportional diffusion scaling, cluster-locality, and hypercube counterexamples on `uniformCubeDensity` documenting the missing logarithm in the Laplace display).
- [`Papers/arxiv_2411_04840/MeanFieldLimit.lean`](Papers/arxiv_2411_04840/MeanFieldLimit.lean): Section 3 (`topologicalLeaderMass`, variational `topologicalRadius` with closed-ball threshold attainment, `localLeaderMass`, `localLeaderMean`, grazing collision scaling `grazingDisplacement`, cubic $C^3$ Taylor remainder bound and limit $\varepsilon^{-1}\mathcal{R}(\varepsilon) \to 0$, second-moment diffusion identities, and strong-form Fokker–Planck and transport operators).
- [`Papers/arxiv_2411_04840/LabelSwitching.lean`](Papers/arxiv_2411_04840/LabelSwitching.lean): Section 4 (`labelTransitionOp`, pointwise and integrated total mass conservation, `ensembleMinVal`, rank-based `geneticWeight`, minimizer invariance, tie-adjusted and strict cardinality bounds, and threshold transition rates `rateLeaderToFollower` and `rateFollowerToLeader`).
- [`Papers/arxiv_2411_04840/NumericalSchemeAndValidation.lean`](Papers/arxiv_2411_04840/NumericalSchemeAndValidation.lean): Sections 5–6 (`nanbuCollisionStep` positivity, mass preservation, and maximal-interaction reduction; `discreteBinaryUpdate`; `discreteLabelStep` mass conservation and positivity; Algorithm 1 stall counters and finite termination; $\ell_\infty$ validation criterion `isSuccessfulRun`; 2- and 4-well Rastrigin and Ackley global minimizer recovery; and `polarizedCBOUpdate` structural comparison).
- `## Formalization Notes`: Statement discrepancies and formalization notes for `arXiv:2411.04840v1`.
