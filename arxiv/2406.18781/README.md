# Learning to Remove Cuts in Integer Linear Programming

Lean 4 formalization of the mathematical theory of cutting plane methods with cut removal from Pol Puigdemont, Stratis Skoulakis, Grigorios Chrysos, and Volkan Cevher, *Learning to Remove Cuts in Integer Linear Programming* (`arXiv:2406.18781`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Learning to Remove Cuts in Integer Linear Programming*
- **Author(s)**: Pol Puigdemont, Stratis Skoulakis, Grigorios Chrysos, Volkan Cevher
- **Copyright**: Copyright © 2024 Pol Puigdemont, Stratis Skoulakis, Grigorios Chrysos, Volkan Cevher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.18781 (`arXiv:2406.18781`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, algorithms, theorems, and corollaries in the compiled paper (`arXiv:2406.18781`), proved under standard Lean axioms:

- **Integer Linear Programs, Cutting Planes & Gomory Cutpools** (`Papers/arxiv_2406_18781/CuttingPlane.lean`):
  - Integer half-space polyhedra (`polyhedronOfCuts`) and integer feasible sets (`intFeasibleSet`) over `n → ℝ` and `intPoints n`, bridged to `Matrix.halfspacePolyhedron`.
  - Fractional LP optimality (`IsFractionalOptimal`), integral ILP optimality (`IsIntegralOptimal`), and exact `argmin` solution sets (`fractionalOptSet`, `integralOptSet`), including `cᵀ x*_frac ≤ cᵀ x*_int` (`fractionalOpt_le_integralOpt`).
  - Cutting planes (`IsCuttingPlane`, Definition 2.1 / `d:cuts`), integer-valid cuts (`IsValidCut`), and the single-cut bound-tightening sandwich inequality (`single_cut_sandwich`).
  - Gomory fractional cutpool existence (`gomory_cutpool_exists`, Theorem 2.2 / `t:cuts`), slack-variable elimination (`slack_variable_elimination`, Appendix A.2), and Chvátal–Gomory floor cut validity (`isValidCut_floor_of_polyhedron_le`).
  - Integrality gap `g_k` and integrality gap closure `IGC_k ∈ [0, 1]` (`integralityGap`, `integralityGapClosure_mem_Icc`, Eq. `eq:igc`).
  - Classical cutting plane method execution traces (`AlgCPTrace`, Algorithm 1 / `alg:CP`), proving preservation of `integralOptSet`, monotonic LP bound improvement (`algCP_fractionalOpt_monotone`), and integer termination soundness (`algCP_optimal_of_mem_intPoints`).
- **Cut Removal Policy, Corollary 3.1 & Cut Quality Metrics** (`Papers/arxiv_2406_18781/CutRemoval.lean`):
  - Objective floor inequality `cᵀ x ≥ ⌈cᵀ x*_k⌉` encoded as `objectiveFloorCut c v = (-c, -⌈v⌉)` and execution traces of the Cutting Plane method with Cut Removal (`AlgCP2Trace`, Algorithm 2 / `alg:CP2`).
  - Full cutpool `argmin` invariance (`algCP2_fullCutpool_integralOptSet_eq`) and single-cut LP relaxation dominance (`algCP2_fullCutpool_ge_singleCut`).
  - **Corollary 3.1 (`c:1`)** (`algCP2_integralOptSet_eq`, `algCP2_integralOptSet_succ_eq`): inductive invariance `argmin_{x ∈ ℤⁿ} {cᵀ x : x ∈ H ∪ P_{k+1}} = argmin_{x ∈ ℤⁿ} {cᵀ x : x ∈ H}` under arbitrary cut removal `P̂_{k+1} ⊆ P_k ∪ C_k` paired with `objectiveFloorCut`.
  - Monotonic fractional LP bound improvement across cut-removal iterations (`algCP2_fractionalOpt_monotone`), termination soundness (`algCP2_optimal_of_mem_intPoints`), and linear constraint pool size bound (`algCP2_card_le`).
  - Greedy look-ahead removal score nonnegativity (`removalScore_nonneg`, Eq. `eq:1`), normalized cutpool quality metric bounds (`normalizedPoolQuality_mem_Icc`, Appendix E), normalized cut violation nonnegativity (`normalizedViolation_nonneg`, Appendix B.3), and a concrete 2-variable fractional ILP instantiation (`exists_nondegenerate_algCP2Trace`).

Empirical neural network training, SCIP solver benchmarks, runtime tables, and randomized instance generation (Section 4 and Appendices A.1, B.1, C, D) are experimental evaluations and are not formalized.

## Module Map

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sections 1–2, Appendix A.2 (`d:cuts`, `alg:CP`, `t:cuts`, `eq:igc`, `subsec:gomory-cuts`) | `Papers/arxiv_2406_18781/CuttingPlane.lean` | `IntHalfspace`, `polyhedronOfCuts`, `intFeasibleSet`, `IsCuttingPlane`, `single_cut_sandwich`, `gomory_cutpool_exists`, `slack_variable_elimination`, `integralityGapClosure_mem_Icc`, `AlgCPTrace`, `algCP_integralOptSet_eq` |
| Section 3, Appendices B.3 & E (`alg:CP2`, `c:1`, `eq:1`, `app:E`) | `Papers/arxiv_2406_18781/CutRemoval.lean` | `objectiveFloorCut`, `AlgCP2Trace`, `algCP2_fullCutpool_ge_singleCut`, `algCP2_integralOptSet_eq`, `algCP2_integralOptSet_succ_eq`, `algCP2_fractionalOpt_monotone`, `removalScore_nonneg`, `normalizedPoolQuality_mem_Icc`, `exists_nondegenerate_algCP2Trace` |
| Umbrella export | `Papers/arxiv_2406_18781.lean` | Re-exports `CuttingPlane` and `CutRemoval` |
