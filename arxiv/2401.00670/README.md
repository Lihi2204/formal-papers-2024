# Hybrid Physics-Informed Metabolic Cybergenetics (`arXiv:2401.00670v1`)

Lean 4 formalization of the hybrid physics-informed metabolic modeling, surrogate training,
single-level optimal control, and state-estimation framework of Sebastián Espinel-Ríos and
José L. Avalos.

## Source & Attribution

- **Title**: *Hybrid physics-informed metabolic cybergenetics: process rates augmented with machine-learning surrogates informed by flux balance analysis*
- **Author(s)**: Sebastián Espinel-Ríos, José L. Avalos
- **Copyright**: Copyright © 2024 Sebastián Espinel-Ríos, José L. Avalos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.00670 (`arXiv:2401.00670v1`); DOI: https://doi.org/10.1021/acs.iecr.4c00001; arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All formalizable mathematical models, equations (Eqs. (1)–(31)),
  dynamical invariance and stability properties, FBA–LP strong duality and single-level bilevel
  reformulation bridges, MSE loss characterizations, receding-horizon MPC / OLO and MHE / FIE
  theorems, Hill and Monod–acetate kinetic laws, pseudo-steady-state enzyme convergence, exact
  `1 → 3 → 3 → 3` ReLU surrogate representation, Pareto yield trade-offs, global ODE
  well-posedness, two-stage batch fermentation dynamics, and FIE exact state reconstruction are
  formalized in full generality. Numerical simulations executed in external Python software
  (COBRApy on the 115-reaction EColiCore2 stoichiometry, PyTorch training, and HILO-MPC
  discretized NLP runs) are represented via their mathematical specifications (`FBANetwork`,
  `ecoliVOptTable1Network`, `ecoliVOptReLUSpec`, `ecoliVOptReLUParams`, `ecoliVOptDynamics`,
  and `ecoliVOptEstimatorSpec`).

## Module Organization

| Paper Section | Equations / Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sections 2–4 (Definitions) | Eqs. (1)–(31), Table 1, Figs. 2–9 | [`Papers.arxiv_2401_00670.Defs`](Papers/arxiv_2401_00670/Defs.lean) | `ProkaryoticDynamics`, `EukaryoticDynamics`, `FeedforwardSurrogate`, `FBANetwork`, `HorizonControlSpec`, `EstimatorSpec`, `OptogeneticStrainSpec`, `ecoliVOptNominal`, `ecoliVOptReLUSpec`, `ecoliVOptDynamics` |
| Sections 2.1–2.4 | Eqs. (1)–(10), Figs. 2a–2b | [`Papers.arxiv_2401_00670.HybridDynamics`](Papers/arxiv_2401_00670/HybridDynamics.lean) | `prokaryotic_biomass_eq_exp`, `scalar_linear_variation_of_constants`, `prokaryotic_enzyme_nonneg`, `eukaryotic_mrna_nonneg`, `eukaryotic_enzyme_nonneg`, `eukaryotic_qss_mrna_reduction`, `hybridExchangeRate_abs_le`, `feedforwardSurrogate_ofMLPSpec_eval` |
| Sections 1 & 2.5 | Eqs. (11)–(19) | [`Papers.arxiv_2401_00670.FBASurrogate`](Papers/arxiv_2401_00670/FBASurrogate.lean) | `enzymeCapacityNonnegEquiv`, `cartesianGrid_card`, `convex_fbaJointFeasibleSet`, `isFBAFeasible_iff_exists_isPrimalFeasible`, `exists_isFBAOptimal_of_feasible`, `fbaBilevelParamProgram_certifiableSet_eq_bilevelFeasibleSet`, `concaveOn_fbaOptVal_linear`, `surrogateMSE_eq_zero_iff` |
| Sections 3.1–3.2 | Eqs. (20)–(27) | [`Papers.arxiv_2401_00670.ControlEstimation`](Papers/arxiv_2401_00670/ControlEstimation.lean) | `samplingTime_eq_timeGridNode`, `clampedPiecewiseConstFun_samplingInterval`, `prokaryotic_olo_fixedInit_le`, `prokaryotic_mpc_tail_feasible`, `eukaryotic_mpc_tail_feasible`, `mheObjective_nonneg`, `mhe_exact_reconstruction_of_posDef`, `fie_disturbanceFree_exact_reconstruction` |
| Sections 4.1–4.5 | Eqs. (28)–(31), Table 1, Figs. 4–9 | [`Papers.arxiv_2401_00670.ItaconateCaseStudy`](Papers/arxiv_2401_00670/ItaconateCaseStudy.lean) | `strictMonoOn_hillActivation`, `tendsto_hillActivation_atTop`, `monodAcetateFactor_strictMono_glc`, `monodAcetateFactor_strictAnti_ace`, `zeroGrowth_enzyme_closed_form`, `ecoliVOptSurrogate_zero_mse`, `ecoliVOpt_yield_tradeoff_regime1`, `ecoliVOpt_table1_fba_feasible`, `ecoliVOpt_existsUnique_clamped_sol_on_Icc`, `ecoliVOpt_stage1_uninduced_growth`, `ecoliVOpt_stage2_induced_production`, `ecoliVOpt_modifiedModel_mismatch`, `ecoliVOpt_fie_exact_reconstruction`, `ecoliVOpt_joint_nonvacuity` |
