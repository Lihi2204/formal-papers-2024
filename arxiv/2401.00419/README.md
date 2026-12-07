# Approximation Algorithms for Job Scheduling with Reconfigurable Resources (`arXiv:2401.00419v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Pierre Bergé, Mari Chaikovskaia, Jean-Philippe Gayon, and Alain Quilliot, *Approximation algorithms for Job Scheduling with reconfigurable resources* (`arXiv:2401.00419v1`). Every problem model, definition, lemma, algorithm, and theorem (Problems 1–3, Definitions 1–5, Lemmas 1–4, Algorithm 1, and Theorems 1–7) is proved unconditionally under standard Lean axioms with zero `sorry`s and zero megatheorem axioms. Three minor algorithmic and analytic details in the intermediate dynamic-programming formulations (Algorithm 1, Equation `eq:min_volume`, and the Section 5.4 summation) are clarified with compiling counterexamples/witnesses and sharp repairs in [Formalization Notes](#formalization-notes); all seven theorems and four lemmas hold unconditionally as stated.

## Source & Attribution

- **Title**: *Approximation algorithms for Job Scheduling with reconfigurable resources*
- **Author(s)**: Pierre Bergé, Mari Chaikovskaia, Jean-Philippe Gayon, Alain Quilliot
- **Copyright**: Copyright © 2024 Pierre Bergé, Mari Chaikovskaia, Jean-Philippe Gayon, Alain Quilliot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.00419v1 (`arXiv:2401.00419v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2401_00419`.

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2401_00419.Defs` | `Multi_Bot`, `Multi_Bot_1P[λ, τ]`, `Multi_Bot_1P`, and `IMS` models; volume, maximum, and scale measures; Graham's LPT theorem (`CslibFrontier`); optimal configurations `p₀(k)`; Lemma 1 (`le:optim_config`). |
| `Papers.arxiv_2401_00419.PolyIMS` | Polynomial-sized block-item `IMS` transformation `I(π)` (`def:transfo_poly`); Lemma 2 (`le:poly_input`); Theorem 3 (`th:approx_1`); Theorem 4 (`th:approx_2`). |
| `Papers.arxiv_2401_00419.CostModel` | `TimeM ℕ` arithmetic/array/loop/while combinators (`addM`, `forNatM`, `foldlTimeM`, `whileFuelM`) and imperative array-backed bounded-DP / recovery step-counted implementations (`dpFillJLoopM`, `dpFillFastM`, `dpScanMinWM`, `dpRecoverJLoopM`, `dpRecoverFastM`) with explicit time bounds. |
| `Papers.arxiv_2401_00419.DPSpecs` | Array-to-table equivalence and correctness specifications for `dpFillJLoopM`, `dpFillFastM`, `dpScanMinWM`, `dpRecoverJLoopM`, and `dpRecoverFastM`. |
| `Papers.arxiv_2401_00419.DPTable` | Pure bounded-DP tables (`dpTable`, `dpBool`, `dpRecover`), exact `j`-loop recurrence equivalence (`dpTable_eq_jLoop`), and Lemma 3 (`le:table`) table soundness and completeness. |
| `Papers.arxiv_2401_00419.BoundedDP` | Theorem 5 (`th:opt_packings`); repaired Algorithm 1 (`botProgDyn`, `botProgDynFastM`, `botProgDynJLoopM`) with actual `TimeM ℕ` step counts; Theorem 6 (`th:dp_lambda`); Formalization Note 1 witness. |
| `Papers.arxiv_2401_00419.UnlimitedPacking` | Non-optimal volume bound `W(P) = P · P(P - 1)/2`; inductive packings `π_0, ..., π_K = π(∞)`; Lemma 4 (`le:induction`, `buildNextPackingM`); Theorem 7 (`th:packing_inf`, `solveMultiBot1PM`); Formalization Note 2 witness. |
| `Papers.arxiv_2401_00419.LPTScheduleM` | Step-counted `TimeM ℕ` implementation of Steps 2–3 (`polyIMSItemsM`, `sortBlockItemsM` via `List.insertionSortM`, `listScheduleBlockItemsM`, `buildScheduleM`, `makespanOfLoadsM`, `lptScheduleOfPackingM`) with `O(K² P² T²)` time bound (`lptScheduleOfPackingM_time_le`). |
| `Papers.arxiv_2401_00419.Main` | Packing collection `Π` (`buildPackingCollectionM`); Theorem 1 (`th:collection` / `th_producing_packing`); Formalization Note 3 witness; full `Bot-approx` algorithm (`botApproxM`); Theorem 2 (`th:main`); concrete witnesses (`section2Example_witness`, `largeOptH_witness`). |

## Mapping from Paper to Lean 4

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2401_00419.*`) |
| :--- | :--- |
| Problem 1 (`pb:multibot`, `main.tex:155-169`) | `MultiBotInstance`, `Schedule`, `Packing`, `associatedPacking`, `periodLoad`, `scheduleMakespan`, `ScheduleFeasible`, `optH`, `IsOptSchedule`, `exists_optSchedule` |
| Definition 1 (`def:volume`, `main.tex:198-203`) | `packingVolume`, `scheduleVolume`, `scheduleVolume_eq_packingVolume` |
| Definition 2 (`def:max`, `main.tex:204-207`) | `packingMax`, `packingMax_le_iff`, `packingMax_associatedPacking_le` |
| Definition 3 (`eq:scale`, `main.tex:211-219`) | `scaleWeight`, `twiceScale`, `packingScale`, `packingScale_eq`, `packingScale_associatedPacking_le` |
| Problem 2 (`pb:ims`, `main.tex:239-263`) | `IMSInstance`, `imsVolume`, `imsMax`, `imsLoad`, `imsMakespan`, `imsOptMakespan`, `imsLptSchedule`, `ims_lpt_four_thirds` |
| Definition 4 (`def:optim_config`, `main.tex:278-282`) | `optConfig`, `optConfig_spec`, `optConfig_ratio_ge`, `cap_optConfig_pos` |
| Lemma 1 (`le:optim_config`, `main.tex:274-293`) | `exists_optSchedule_nonOpt_le`, `exists_optPacking_nonOpt_lt` |
| Theorem 1 (`th:collection` / `th_producing_packing`, `main.tex:314-322,765-769`) | `buildPackingCollectionM`, `buildPackingCollection`, `buildPackingCollection_card_le`, `buildPackingCollection_spec`, `buildPackingCollectionM_time_le`, `buildPackingCollection_cost_isBigO` |
| Theorem 2 (`th:main`, `main.tex:338-350`) | `botApproxM`, `botApprox`, `botApprox_feasible`, `botApprox_four_thirds_approx`, `botApprox_four_thirds_approx_rat`, `botApproxM_time_le`, `botApprox_cost_isBigO` |
| Definition 5 (`def:transfo_poly` / `def_IMS`, `main.tex:364-371`) | `BlockItem`, `blockAlpha`, `pairBlockItems`, `polyIMSItems`, `polyIMS`, `scheduleOfIMSAssignment`, `lptScheduleOfPacking`, `lptScheduleOfPackingM`, `lptScheduleOfPackingM_spec`, `lptScheduleOfPackingM_time_le` |
| Lemma 2 (`le:poly_input`, `main.tex:379-400`) | `polyIMS_card_le`, `polyIMS_card_isBigO`, `polyIMS_volume_eq`, `polyIMS_item_size_le_third_optH` |
| Theorem 3 (`th:approx_1`, `main.tex:403-411`) | `lpt_approx_large_optH`, `lpt_approx_large_optH_rat` |
| Theorem 4 (`th:approx_2`, `main.tex:414-440`) | `lpt_approx_small_optH`, `lpt_approx_small_optH_rat` |
| Problem 3 (`pb:multibot1`, `main.tex:462-478`) | `MultiBot1PFeasible`, `IsOptMultiBot1P`, `IsOptMultiBot1PUnlim`, `exists_optMultiBot1PUnlim` |
| Theorem 5 (`th:opt_packings`, `main.tex:488-503`) | `optPackings_properties` |
| Lemma 3 (`le:table`, `main.tex:549-650`) | `dpTable`, `dpBool`, `dpRecover`, `dpTable_sound`, `dpTable_complete`, `dpTable_spec`, `dpBool_zero_eq_false`, `dpTable_eq_jLoop` |
| Algorithm 1 (`algo:progdyn`, `main.tex:653-684`) & Theorem 6 (`th:dp_lambda`, `main.tex:688-698`) | `botProgDynFastM`, `botProgDynJLoopM`, `botProgDyn`, `botProgDynFastM_spec`, `botProgDynJLoopM_spec`, `botProgDyn_spec`, `botProgDynJLoopM_time_le`, `botProgDynFastM_time_le`, `botProgDyn_jLoop_cost_isBigO`, `botProgDyn_fast_cost_isBigO` |
| Lemma 4 (`le:induction`, `main.tex:730-749`) | `nonOptVolBound`, `nonOptVol_le_bound`, `IsInductivePacking`, `piZero`, `isInductivePacking_piZero`, `singleJobVolScore`, `buildNextPackingM`, `buildNextPacking`, `buildNextPacking_spec`, `buildNextPackingM_time_le`, `buildNextPacking_cost_isBigO` |
| Theorem 7 (`th:packing_inf`, `main.tex:751-757`) | `solveMultiBot1PM`, `solveMultiBot1P`, `solveMultiBot1P_spec`, `solveMultiBot1PM_time_le`, `solveMultiBot1P_cost_isBigO` |
| Section 2.1 / Figure 1 example & `H* ≥ 3P` witness (`main.tex:153,180,221`) | `section2ExampleInst`, `section2ExampleSchedule`, `section2Example_witness`, `largeOptHWitnessInst`, `largeOptHWitnessSchedule`, `largeOptH_witness` |

## Upstream Library Reuse

This formalization directly reuses existing `CslibFrontier` and `Cslib` scheduling, step-counted computation, sorting, and asymptotic-cost abstractions:

- `Cslib.Algorithms.Lean.TimeM`: `TimeM ℕ` monadic step-counted computations (bind/pure/tick time laws) used across `CostModel`, `BoundedDP`, `UnlimitedPacking`, `LPTScheduleM`, and `Main` so every complexity theorem bounds `(algoM ...).time` of the actual executable algorithm.
- `Cslib.Algorithms.Lean.Sort.Insertion`: `List.orderedInsertM`, `List.insertionSortM` (`sortBlockItemsM` in `LPTScheduleM`).
- `CslibFrontier.Algorithms.Lean.Scheduling.IdenticalMachines`: `load`, `prefixLoad`, `makespan`, `optMakespan`, `IsListSchedule`, `listSchedule`, `load_le_of_forall_completion_le`, `sum_prefixLoad`, `prefixLoad_succ`.
- `CslibFrontier.Algorithms.Lean.Scheduling.LPT`: `lptOrder`, `antitone_comp_lptOrder`, `lptSchedule`, `makespan_lptSchedule`, `makespan_lptSchedule_le` (recalled directly for Graham's `4/3`-approximation theorem `ims_lpt_four_thirds`).
- `CslibFrontier.Foundations.Analysis.Asymptotics.CostBound`: `Cslib.CostIsBigO` and `Cslib.CostIsBigO.of_le_nat` (used for the polynomial step-count bounds in Lemma 2, Theorem 6, Lemma 4, Theorem 7, Theorem 1, and Theorem 2).

## Formalization Notes

Three minor discrepancies between intermediate formulas in `main.tex` (`arXiv:2401.00419v1`) and the surrounding proofs are resolved cleanly without weakening any lemma or theorem statement:

1. **Volume minimization in Algorithm 1 (`algo:progdyn`, `main.tex:677-681`)**: The pseudocode tests `Bool[λ, K, λT, T]` and immediately returns `Recover(λ, K, λT, T)`, which maximizes production of job type `K` within volume budget `λT` rather than minimizing total packing volume `H = vol(π)`. On the concrete instance `counterexampleAlgo1Inst` (`K = 1, P = 2, T = 2, c_{1,1} = c_{2,1} = 1, d_1 = 1, λ = 1 = H*`), `Recover(1, 1, 2, 2)` returns a packing of volume `2` whereas an optimal packing has volume `1` (`Papers.arxiv_2401_00419.literal_algo1_not_optimal`, proved under standard Lean axioms). Scanning `W = 0, 1, ..., λT` for the smallest `W` with `Bool[min(P, λ), K, W, T] = true` (as done in `botProgDyn` / `botProgDynFastM`, and also clamping `p ≤ min(P, λ)` when `λ > P`) recovers a minimum-volume optimal packing for `Multi_Bot_1P[λ, T]` at `O(λT)` additional cost, preserving Theorem 6 (`botProgDyn_spec`) and all downstream results.
2. **Resource-size factor in Equation `eq:min_volume` (`main.tex:741`) in Lemma 4 (`le:induction`)**: The displayed expression `W + ⌈(d_{j+1} - Table[P, 1, W, 0]) / c_{p₀(j+1), j+1}⌉` omits the multiplicative resource-size factor `p₀(j+1)` on the ceiling term (each `p₀`-resource contributes `p₀` units of volume, not `1`) as well as clamping `d_{j+1} - Table[P, 1, W, 0]` at `0`. On `counterexampleEqMinVolInst` (`K = 1, P = 4, T = 1, c_{2,1} = 1, c_{4,1} = 3, d_1 = 4, p₀ = 4`), minimizing the literal expression without the `p₀` factor uniquely selects `W = 0` (yielding a packing of volume `8`), whereas `W = 2` yields an optimal packing of volume `6` (`Papers.arxiv_2401_00419.literal_eq_min_volume_suboptimal`, proved under standard Lean axioms). Including the factor `p₀(k)` and nonnegative subtraction in `singleJobVolScore` restores exact optimality for Lemma 4 (`buildNextPacking_spec`) and Theorem 7 (`solveMultiBot1P_spec`).
3. **Complexity summation in Section 5.4 (`subsec:proof`, `main.tex:766`) vs. Theorem 1 (`th:collection`, `main.tex:315`)**: Summing the `j`-loop complexity `O(λ³ T³ K)` of Theorem 6 over `1 ≤ λ ≤ 3P - 1` yields `Θ(K P⁴ T³)` rather than `O(K P³ T³)`, because `P⁴ ≤ ∑_{λ=1}^{3P-1} λ³` for all `P ≥ 1` (`Papers.arxiv_2401_00419.sum_cubes_ge_fourth_power`). However, the unbounded-knapsack recurrence `dpTable` computes the exact same table (`Papers.arxiv_2401_00419.dpTable_eq_jLoop`) in `O(1)` transitions per state (`botProgDynFastM`, `O(λ² T² K)` total per `λ`, `botProgDyn_fast_cost_isBigO`), whose sum over `1 ≤ λ ≤ 3P - 1` is `O(K P³ T²) ⊆ O(K P³ T³)`. Consequently, `buildPackingCollectionM` satisfies Theorem 1's stated bound `O(K P³ T³ + K P⁷)` verbatim (`buildPackingCollection_cost_isBigO`).
