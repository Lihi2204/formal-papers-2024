# Core-Conditioned Regularized Matrix Tri-Factorization for High-Dimensional Structured Systems (`arXiv:2409.06321`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ronald Katende, *Core-Conditioned Regularized Matrix Tri-Factorization for High-Dimensional Structured Systems* (`arXiv:2409.06321`, dated `2026-05-12`).

## Formalization Notes

None; see `## Formalization Notes`.

Source: Ronald Katende, *Core-Conditioned Regularized Matrix Tri-Factorization for High-Dimensional Structured Systems* (`arXiv:2409.06321`, dated `2026-05-12`).

## Source & Attribution

- **Title**: *Core-Conditioned Regularized Matrix Tri-Factorization for High-Dimensional Structured Systems*
- **Author(s)**: Ronald Katende
- **Copyright**: Copyright © 2026 Ronald Katende (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.06321 (`arXiv:2409.06321v2`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, propositions, theorems, corollaries, algorithms, per-sweep complexity estimates, and illustrative examples in `preprint.tex` (Sections 1–5 and the diagnostic definitions in Section 6) are formalized inside `namespace Papers.arxiv_2409_06321` with zero `sorry` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or conjecture axioms.

Notes on scope and standing mathematical hypotheses:
- Section 6 (`fig:main_*`) and Appendix A (`tab:app-convergence-summary`) report empirical multi-seed numerical validation experiments (synthetic runs with random seeds `13, 29, 47, 71, 101`) rather than mathematical theorems; the formalization covers the mathematical diagnostic quantities (`relErr`, `cleanErr`, `relObjDecrease`, `relStepSize`) rather than experimental plots/tables.
- In Theorem 2 (`core_conditioning_and_block_bounds`), rank positivity `[NeZero r]` (`r ≥ 1`) is stated explicitly so that `coreAdmissibleSet r δ M` is nonempty (witnessed by `δ • 1`).
- In Corollary 1 (`local_factor_stability_under_gauge_fixing`), local factor Lipschitz stability is formulated over an arbitrary smooth gauge-fixed subspace (instantiated concretely by `anchorGaugeSubmodule` and `anchorGaugeBase`, which remove invertible `(S, T)` gauge ambiguity whenever `r ≤ min m n`) on an open convex neighborhood satisfying local second-order strong convexity; `exists_nontrivial_local_factor_stability_witness` proves joint satisfiability of all hypotheses on a non-degenerate `3 × 3` rank-`2` instance.
- As noted in Section 7.1 of the paper, Kurdyka–Łojasiewicz full-sequence convergence (Theorem 3, `alternating_convergence_full_data_quadratic`) applies to the unconstrained exact quadratic alternating sequence (`altSeq` / `algUnconstrainedSeq`), while the core-projected backtracked sweep (`algConditionedSeq`) is proved to preserve `coreAdmissibleSet r δ M` and monotonically decrease `quadraticObjective` at every iteration.

## Module Structure and Source Correspondence

All declarations live in `namespace Papers.arxiv_2409_06321` and are re-exported by `Papers/arxiv_2409_06321.lean`:

| Module | Source sections & labels | Key formalized declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2409_06321/Defs.lean` | §2 (`eq:main_objective`, `eq:quadratic_regularizer`, `eq:core_constraint`, `eq:weighted_objective`, Assumption 1), §3 (`eq:main_quadratic_objective`, `eq:main_weighted_residual`, `eq:core_conditioned_set`) | `modelClass`, `condNumber`, `quadraticReg`, `mainObjective`, `quadraticObjective`, `weightedObjective`, `weightedObjectiveEReal`, `coreAdmissibleSet`, `isCompact_coreAdmissibleSet`, `IsCoerciveReg`, `isCoerciveReg_quadraticReg` |
| `Papers/arxiv_2409_06321/ScopeAndExistence.lean` | §2.1 Proposition 1, §2.2 Assumption 1 & Proposition 2, §2.3 (`eq:gauge_transform`) | `mem_modelClass_iff_rank_le`, `exists_triFactor_of_rank_eq_of_le`, `exists_rank_eq_not_mem_modelClass`, `exists_global_minimizer_mainObjective`, `exists_global_minimizer_quadraticObjective`, `exists_constrained_minimizer_quadraticObjective`, `exists_global_minimizer_weightedObjective`, `gauge_transform_eq`, `quadraticObjective_unitary_gauge`, `infinite_factor_triples_of_mem_modelClass` |
| `Papers/arxiv_2409_06321/BlockUpdatesAndConditioning.lean` | §2.4 (`eq:P_update`, `eq:Q_update`, `eq:D_update`), §3.2 Theorem 2 (`thm:core_conditioning`, `eq:kappa_D_bound`–`eq:D_operator_condition`), §4.1 (`eq:algorithm_P_update`–`eq:algorithm_Q_update`) | `pUpdateMat`, `qUpdateMat`, `sylvesterCoreOp`, `sylvesterCoreMat`, `dUpdateMat`, `posDef_pUpdateNormalMat`, `posDef_qUpdateNormalMat`, `posDef_sylvesterCoreMat`, `spectrum_sylvesterCoreMat`, `quadraticObjective_sub_{p,d,q}UpdateMat`, `existsUnique_isMin_{p,d,q}Block`, `condNumber_le_div_of_mem_coreAdmissibleSet`, `core_conditioning_and_block_bounds` |
| `Papers/arxiv_2409_06321/RankBenchmarkAndStability.lean` | §3.1 Theorem 1 (`thm:rank_benchmark_oracle`), §3.4 Theorem 4 (`thm:product_stability`), Corollary 1 (`cor:local_factor_stability`) | `FactorSpace`, `factorEquiv`, `isGLB_frobenius_sq_triFactor`, `sInf_frobenius_sq_triFactor`, `regularized_weighted_oracle_inequality`, `product_stability_under_perturbation`, `exact_reference_product_stability`, `anchorGaugeSubmodule`, `anchorGauge_removes_invariance`, `local_factor_stability_under_gauge_fixing`, `not_global_factor_lipschitz_quadraticReg`, `exists_nontrivial_local_factor_stability_witness` |
| `Papers/arxiv_2409_06321/AlternatingConvergence.lean` | §3.3 (`eq:P_exact_update`–`eq:Q_exact_update`, Theorem 3 `thm:alternating_convergence`) | `altSweepStep`, `altSeq`, `altSeq_matches_exact_updates`, `altSeq_objective_antitone`, `altSeq_sufficient_decrease`, `isBounded_range_altSeq`, `summable_altSeq_diff_norm_sq`, `contDiff_quadObjFun`, `fderiv_quadObjFun_apply`, `isSubdiffKLFun_quadObjEReal`, `altSeq_relative_error`, `alternating_convergence_full_data_quadratic`, `summable_altSeq_factor_diff_norms` |
| `Papers/arxiv_2409_06321/AlgorithmAndExamples.lean` | §2.5, §3.5, §4.1 (`alg:ccd_tf`), §4.2, §5 (`ex:exact_rank`–`ex:scaling`), §6 diagnostics | `svdClipSingularValues`, `svdClipSingularValues_mem_coreAdmissibleSet`, `not_convex_coreAdmissibleSet`, `condCoreStep`, `algConditionedSeq`, `algConditionedSeq_mem_coreAdmissibleSet`, `algConditionedSeq_objective_antitone`, `algUnconstrainedSeq_eq_altSeq`, `relErr`, `cleanErr`, `relObjDecrease`, `relStepSize`, `stoppingCriterion`, `denseSweepOps_le_bigO`, `denseSweepOps_square_le`, `sparseSweepOps_le_bigO`, `sparseSweepOps_le_denseSweepOps`, `example1_exact_rank`–`example5_scaling_numbers` |

## Building and Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2409_06321'
lake exe axioms --module 'Papers.arxiv_2409_06321'
```
