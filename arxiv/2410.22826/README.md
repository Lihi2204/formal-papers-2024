# Distributionally Robust Linear Quadratic Gaussian Regulator with Stationary Distributions

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Distributionally Robust Linear Quadratic Gaussian Regulator with Stationary Distributions*
- **Author(s)**: Alain Schöbi, Nicolas Lanzetti, Florian Dörfler, Raffaello D'Andrea, Antonio Terpin
- **Copyright**: Copyright © 2026 Alain Schöbi, Nicolas Lanzetti, Florian Dörfler, Raffaello D'Andrea, Antonio Terpin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22826 (`arXiv:2410.22826v5`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, standing assumptions, motivating example,
main minimax/Nash equilibrium theorem, nonzero-mean counterexample, Regularized Iterated Best
Response (IBR) algorithm, Frank–Wolfe equivalence, and convergence guarantees of `arXiv:2410.22826`
inside `namespace Papers.arxiv_2410_22826`, exported via `Papers/arxiv_2410_22826.lean`.

All formalized declarations are proved from **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

## Module Layout

- `Papers/arxiv_2410_22826.lean`: top-level umbrella re-exporting all six paper modules.
- `Papers/arxiv_2410_22826/Setup.lean`: finite-horizon time-varying LQG system model
  (`DRLQGSystem`), stationary product disturbance measures, 2-Wasserstein ambiguity sets
  $\mathcal{W}$ and $\mathcal{W}_{\mathcal{N}}$, Gelbrich covariance balls $\mathcal{G}$ and
  positive-definite reduced balls $\mathcal{G}'$, causal measurable and linear policy classes
  $\Pi$ and $\Pi_{\mathrm{lin}}$, purified-output feedback parameterization, and expected cost
  bridges.
- `Papers/arxiv_2410_22826/MotivatingExample.lean`: two-step rotational-dynamics motivating
  example (`sections/introduction/related.tex`) demonstrating strict suboptimality of the
  nonstationary minimax controller under stationary disturbance ambiguity.
- `Papers/arxiv_2410_22826/NashEquilibrium.lean`: compact reduced causal gain sets
  $\mathcal{K}' \subseteq \mathcal{K}'' \subseteq \mathcal{K}$, covariance saddle-point existence
  and lifting, game values and security levels ($\diamondsuit$ and $\heartsuit$), and **Theorem 1**
  (`thm:main-result`).
- `Papers/arxiv_2410_22826/NonzeroMeanCounterexample.lean`: two-step scalar counterexample
  (`sections/theory/extension/counterexample.tex`) proving non-existence of a Nash equilibrium over
  affine output-feedback policies and unconstrained-mean stationary Gaussian Wasserstein balls.
- `Papers/arxiv_2410_22826/Algorithm.lean`: **Algorithm 1** (`algo:regularized-ibr`), formalizing
  the LQG Engineer's turn, the closed-form bisection Gelbrich Devil's turn, trajectory dynamics
  with delay parameter $\delta \in \{0, 1\}$, and an executable iterate sequence.
- `Papers/arxiv_2410_22826/Convergence.lean`: **Theorem 2** (`thm:convergence`) in both the
  simultaneous damped best-response regime (a) and the unit-step alternating Frank–Wolfe regime
  (b), Danskin smoothness of the inner minimax envelope, step-by-step Frank–Wolfe equivalence, and
  the $\mathcal{O}(1/k)$ suboptimality rate remark.

## Paper-to-Lean Correspondence

| Paper Reference | Mathematical Content | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section I (`setting.tex`, `disturbances.tex`, `ass:disturbances`, `ass:references`) | Time-varying dynamics, quadratic cost, stationary product laws, 2-Wasserstein ambiguity sets $\mathcal{W}$ and $\mathcal{W}_{\mathcal{N}}$, strict inclusion $\mathcal{W}_{\mathcal{N}} \subsetneq \mathcal{W}$ | `Papers.arxiv_2410_22826.DRLQGSystem`, `Papers.arxiv_2410_22826.ambiguitySet`, `Papers.arxiv_2410_22826.gaussianAmbiguitySet`, `Papers.arxiv_2410_22826.exists_nonGaussian_mem_ambiguitySet_diff` |
| Section I.A (`related.tex:77-145`) | Motivating stationary vs. nonstationary 2-step example: nonstationary minimax value $4680/11$ at $\kappa_2^\dagger = 9/11$ vs. stationary cost $< 373 < 390 < \sup \mathcal{J}_{\mathrm{stat}}(\kappa^\dagger, \cdot)$ | `Papers.arxiv_2410_22826.motivatingNonstatMinimax`, `Papers.arxiv_2410_22826.motivatingStatLowerBound_nonstatPolicy`, `Papers.arxiv_2410_22826.motivatingStatUpperBound_tunedPolicy`, `Papers.arxiv_2410_22826.motivating_stationary_suboptimality_gap` |
| Section II.B & Appendix (`preliminaries.tex`, `matrices.tex`) | Purified-output gain bijection $\mathcal{K} \to \Pi_{\mathrm{lin}}$, Gelbrich projection $\mathcal{W} \to \mathcal{G}$, linear-quadratic trace cost $\mathcal{J}_{\mathrm{lin}}(K, \Sigma)$, Gaussian LQG optimality over $\Pi$ | `Papers.arxiv_2410_22826.drlqgPolicyOfGain`, `Papers.arxiv_2410_22826.gelbrichAmbiguitySet`, `Papers.arxiv_2410_22826.drlqgLinearCost`, `Papers.arxiv_2410_22826.exists_mem_gelbrichAmbiguitySet_cost_eq`, `Papers.arxiv_2410_22826.exists_mem_causalGainSet_isMin_measurablePolicySet` |
| Section II.A & II.C (`theorem.tex`, `proof.tex`, **Theorem 1** `thm:main-result`) | Existence of linear-Gaussian Nash equilibrium $(\pi^\star, \mathbb{P}^\star) \in \Pi_{\mathrm{lin}} \times \mathcal{W}_{\mathcal{N}}$ over $\Pi \times \mathcal{W}$, security-level equality $\diamondsuit = \heartsuit$, strong minimax identity, and DR-LQG optimality of every Nash equilibrium | `Papers.arxiv_2410_22826.IsDRLQGNashEquilibrium`, `Papers.arxiv_2410_22826.isMinOn_drlqgWorstCaseCost_of_isDRLQGNashEquilibrium`, `Papers.arxiv_2410_22826.exists_drlqg_covariance_saddlePoint`, `Papers.arxiv_2410_22826.exists_linear_gaussian_nashEquilibrium` |
| Section II.D (`counterexample.tex`) | Nonzero-mean counterexample: maximin value $28$ vs. strict profitable Gaussian mean/variance deviation destroying Nash equilibrium in $\Pi_{\mathrm{aff}} \times \mathcal{W}_{\mathcal{N}}^\odot$ | `Papers.arxiv_2410_22826.maximin_value_eq_twentyEight`, `Papers.arxiv_2410_22826.starPolicy_unique_minimizer_starNoiseLaw`, `Papers.arxiv_2410_22826.no_nash_equilibrium_nonzero_mean` |
| Section III.A & III.B (`algo.tex`, `standalone.tex`, `technicalities.tex`, **Algorithm 1** `algo:regularized-ibr`) | Compact reduced sets $\mathcal{K}', \mathcal{K}'', \mathcal{G}'$, LQG Engineer's turn, closed-form bisection Gelbrich Devil's turn, Regularized IBR dynamics | `Papers.arxiv_2410_22826.drlqgReducedGainSet`, `Papers.arxiv_2410_22826.reducedGelbrichAmbiguitySet`, `Papers.arxiv_2410_22826.engineerTurn_spec`, `Papers.arxiv_2410_22826.devilTurn_spec`, `Papers.arxiv_2410_22826.IsRegularizedIBRTraj`, `Papers.arxiv_2410_22826.regularizedIBRIterate` |
| Section III.A & III.B (`standalone.tex`, `convergence.tex`, **Theorem 2(a)** `thm:convergence`) | Convergence of simultaneous damped best response ($\alpha_k = \beta_k \to 0$, $\sum \beta_k = \infty$, $\delta = 0$) to covariance saddle points and DR-LQG Nash equilibria, plus value convergence | `Papers.arxiv_2410_22826.regularizedIBR_convergence_simultaneous` |
| Section III.A & III.C (`standalone.tex`, `equivalence.tex`, **Theorem 2(b)** `thm:convergence` & Rate Remark) | Concavity and Danskin $L$-smoothness of $g(\Sigma) = \min_{K \in \mathcal{K}'} \mathcal{J}_{\mathrm{lin}}(K, \Sigma)$, equivalence of Algorithm 1 ($\alpha_k = 1, \delta = 1$) with Frank–Wolfe, accumulation-point and value convergence, and $\mathcal{O}(1/k)$ suboptimality rate for $\beta_k = 2/(k+2)$ | `Papers.arxiv_2410_22826.concaveOn_and_smooth_drlqgEnvelope`, `Papers.arxiv_2410_22826.isRegularizedIBRTraj_unit_alt_iff_frankWolfe`, `Papers.arxiv_2410_22826.regularizedIBR_convergence_alternating`, `Papers.arxiv_2410_22826.regularizedIBR_rate_alternating` |

## Notes on Empirical Plots and Prose Sections

Section I.B (`sections/introduction/numerical.tex`) reports empirical Monte Carlo simulation
histograms for a nonlinear inverted-pendulum benchmark, Figure 3 (`figures/fig3.pdf`) illustrates
empirical suboptimality curves, and Section IV (`sections/conclusion.tex`) discusses future
engineering directions; these empirical simulation plots and prose commentary contain no
additional mathematical theorem statements beyond the formalized results above.
