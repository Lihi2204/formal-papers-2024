# Fixed-Stress Splitting Approach for Contact Problems in a Porous Medium

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tameem Almani and Kundan Kumar, *"Fixed stress splitting approach for contact problems in a porous medium"* (`arXiv:2407.13459v1`, `arXiv:2407.13459v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2407_13459`.

## Source & Attribution

- **Title**: *Fixed stress splitting approach for contact problems in a porous medium*
- **Author(s)**: Tameem Almani, Kundan Kumar
- **Copyright**: Copyright © 2024 Tameem Almani, Kundan Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.13459 (`arXiv:2407.13459v1`, `arXiv:2407.13459v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2407_13459` and are re-exported by [`Papers/arxiv_2407_13459.lean`](Papers/arxiv_2407_13459/):

- [`Papers/arxiv_2407_13459/Model.lean`](Papers/arxiv_2407_13459/Model.lean):
  - Fixed-stress stabilization constant `fixedStressBeta` ($\beta = \frac{1}{M\alpha^2} + \frac{c_f}{\alpha^2}\varphi_0 + \frac{1}{\lambda}$), strict lower bound `one_lt_lam_mul_fixedStressBeta`, and contraction factor identity and strict bound `contractionFactor_formula` and `contractionFactor_lt_one` ($(1/(\lambda\beta))^2 < 1$).
  - Volumetric mean total stress `volumetricTotalStress` and consecutive increment `deltaVolumetricStress`.
  - Continuous and discrete frictionless Signorini contact mechanics (`mechForcingFunctional`, `continuous_signorini_contact_identity`, `IsContinuousBiotSignoriniMechSol`, `IsDiscreteBiotSignoriniMechSol`), mixed Darcy flow (`IsDiscreteBiotFlowSol`), coupled monolithic discrete Biot–Signorini system (`IsMonolithicDiscreteBiotSignoriniSol`), and uniqueness (`eq_of_isMonolithicDiscreteBiotSignoriniSol`).
- [`Papers/arxiv_2407_13459/SplittingScheme.lean`](Papers/arxiv_2407_13459/SplittingScheme.lean):
  - Decoupled fixed-stress flow subproblem (`IsFixedStressFlowStep`), discrete Signorini contact mechanics subproblem (`IsFixedStressMechStep`), combined iteration step (`IsFixedStressStep`), and infinite iterate sequences (`IsFixedStressTrajectory`).
  - Unique solvability of each decoupled flow step (`existsUnique_fixedStressFlowStep`) via augmented coercive Lax–Milgram on $H(\mathrm{div}; \Omega) \times L^2(\Omega)$ for arbitrary closed subspaces $(Z_h, Q_h)$ with $\nabla \cdot Z_h \subseteq Q_h$, and unique solvability of each decoupled Signorini mechanics step (`existsUnique_fixedStressMechStep`).
  - Existence of infinite fixed-stress trajectories (`exists_fixedStressTrajectory`) and strong-limit consistency (`isMonolithicDiscreteBiotSignoriniSol_of_tendsto`).
- [`Papers/arxiv_2407_13459/Contraction.lean`](Papers/arxiv_2407_13459/Contraction.lean):
  - Step (1) flow difference identities and energy estimates (`flow_pressure_diff_identity`, `flow_pressure_diff_bound`, `flow_flux_diff_identity`, `flow_combined_diff_bound`).
  - Step (2) two-iterate Signorini variational inequality monotonicity bound (`mechanics_diff_bound`, `mechanics_scaled_diff_bound`).
  - **Theorem 1** (`fixedStress_contraction`): composite volumetric stress contraction with simultaneous dissipation control on $\|\mathbf{K}^{-1/2} \delta\mathbf{z}_h^{n+1,k}\|^2$, $\|\boldsymbol{\varepsilon}(\delta\mathbf{u}_h^{n+1,k})\|^2$, and $\|\nabla \cdot \delta\mathbf{u}_h^{n+1,k}\|^2$.
  - **Remark 1** (`fixedStress_general_stabilization_bound`): generalized stabilization energy estimate for arbitrary $L > \alpha^2 / (2\lambda)$.
- [`Papers/arxiv_2407_13459/Convergence.lean`](Papers/arxiv_2407_13459/Convergence.lean):
  - **Remark 2** geometric decay of increments in all norms: `geom_decay_deltaVolumetricStress` in $L^2(\Omega)$, `geom_decay_pressure` in $L^2(\Omega)$, `geom_decay_displacement` in $H^1(\Omega)^d$ via the clamped first Korn inequality, and `geom_decay_flux_hdiv` in $H(\mathrm{div}; \Omega)$.
  - Strong convergence theorem (`fixedStress_converges_to_monolithic`): every fixed-stress trajectory converges strongly in $L^2(\Omega) \times H(\mathrm{div}; \Omega) \times H^1(\Omega)^d$ to the unique monolithic discrete Biot–Signorini solution.
  - Non-vacuity witness (`unitBall_fixedStress_nondegenerate_witness`): explicit instantiation of all hypotheses on a 2D poroelastic contact problem on the unit disk $B(0, 1) \subseteq \mathbb{R}^2$ with contraction rate $1/4$.

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2407.13459v1`) | Lean Declaration (`Papers.arxiv_2407_13459`) |
|---|---|
| Section 2.1, eqs. (1)–(7) (continuous Signorini contact & weak form) | `mechForcingFunctional`, `continuous_signorini_contact_identity`, `IsContinuousBiotSignoriniMechSol` |
| Section 2.2, eqs. (8)–(9) (coupled monolithic discrete Biot–Signorini) | `IsDiscreteBiotSignoriniMechSol`, `IsDiscreteBiotFlowSol`, `IsMonolithicDiscreteBiotSignoriniSol`, `eq_of_isMonolithicDiscreteBiotSignoriniSol` |
| Section 2.2, eqs. (10)–(14) (fixed-stress iterative splitting scheme) | `IsFixedStressFlowStep`, `IsFixedStressMechStep`, `IsFixedStressStep`, `IsFixedStressTrajectory`, `existsUnique_fixedStressFlowStep`, `existsUnique_fixedStressMechStep`, `exists_fixedStressTrajectory` |
| Section 2.3, Step (1) (flow energy estimates) | `flow_pressure_diff_identity`, `flow_pressure_diff_bound`, `flow_flux_diff_identity`, `flow_combined_diff_bound` |
| Section 2.3, Step (2) (Signorini elasticity monotonicity estimate) | `mechanics_diff_bound`, `mechanics_scaled_diff_bound` |
| Section 2.3, **Theorem 1** (contraction of fixed-stress splitting) | `fixedStressBeta`, `contractionFactor_formula`, `contractionFactor_lt_one`, `fixedStress_contraction` |
| Section 2.3, **Remark 1** (general stabilization parameter $L > \alpha^2/(2\lambda)$) | `fixedStress_general_stabilization_bound` |
| Section 2.3, **Remark 2** & **Remark 3** (geometric decay & strong convergence for general conforming spaces) | `geom_decay_deltaVolumetricStress`, `geom_decay_pressure`, `geom_decay_displacement`, `geom_decay_flux_hdiv`, `isMonolithicDiscreteBiotSignoriniSol_of_tendsto`, `fixedStress_converges_to_monolithic` |

## Scope

- All results are proved unconditionally from the hypotheses stated in the paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
- Section 3 of the preprint consists solely of concluding prose and future-work outlook with no mathematical claims.
