# Formalization of "A Polynomial-Time Algorithm for Fair and Efficient Allocation with a Fixed Number of Agents"

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ryoga Mahara, *"A Polynomial-Time Algorithm for Fair and Efficient Allocation with a Fixed Number of Agents"* (`arXiv:2411.01810v1`), proved `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Polynomial-Time Algorithm for Fair and Efficient Allocation with a Fixed Number of Agents*
- **Author(s)**: Ryoga Mahara
- **Copyright**: Copyright © 2024 Ryoga Mahara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.01810v1 (`arXiv:2411.01810v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

Every compiled definition, algorithm, proposition, observation, example, lemma, corollary, and theorem in `main.tex` is formalized in `namespace Papers.arxiv_2411_01810` and exported via `Papers/arxiv-2411.01810.lean`.

The formalization directly reuses upstream canonical carriers and theorems from `Cslib`, `CslibFrontier`, and `Mathlib`:

- **Fair division & Fisher market carriers (`CslibFrontier`)**:
  - `Cslib.GameTheory.FairDivision.Indivisible.AdditiveValuation`, `BundleAllocation`, `BundleAllocation.IsComplete`, `MonotoneValuation.IsEF1`, `MonotoneValuation.IsParetoOptimal` (from `CslibFrontier.GameTheory.FairDivision.Indivisible.Basic`)
  - `Cslib.GameTheory.Market.LinearFisherMarket`, `LinearFisherMarket.IsEquilibrium`, `LinearFisherMarket.IsEquilibrium.isParetoOptimal` (from `CslibFrontier.GameTheory.Market.EisenbergGale`, used directly to prove Proposition 2.1 and Lemma 2.4)
- **Multi-tape Turing-machine polynomial time (`CslibFrontier`)**:
  - `Turing.MultiTapeTM.ComputableInPolyTime`, `encRat`, `encUnary`, `encList`, `encPair`, `encOption`, and the rational/list/iteration polynomial-time combinators (`iterateWith_spec`, `foldl_spec`, `length_encRat_*`) used to certify both Algorithm 1 (`mainAlgorithmList n`) and the full general solver (`generalAlgorithmList n`) for every fixed number of agents `n > 0`.

## Module Overview

- `Papers/arxiv-2411.01810.lean` — root export module re-exporting all submodules.
- `Papers/arxiv-2411.01810/Defs.lean` — fractional allocations, `IsFractionalParetoOptimal`, `nashSocialWelfare`, `IsValidInstance`, `SatisfiesHallCondition`, `IsPriceEnvyFree1`, MBB sets/graphs, Proposition 2.1, Observation 2.2, Example 2.3, and Lemma 2.4.
- `Papers/arxiv-2411.01810/Algorithms.lean` — prefix instances, Observation 3.2, augmented MBB graph distances and deterministic shortest paths, Algorithm 3 (`Transfer`), Algorithm 2 (`FindSolution`), and Algorithm 1 (`Main Algorithm`).
- `Papers/arxiv-2411.01810/Correctness.lean` — `StepInv` loop invariant, Corollary 4.4 (`cor:L={k}`), Lemma 4.2 (`lem:mbb`), Lemma 4.3 (`lem:pEF1invariant`), and Lemma 3.3 (`lem:price`) inside `FindSolution`.
- `Papers/arxiv-2411.01810/Termination.lean` — lexicographic potential vector `potentialVec` / `PotentialLt`, stars-and-bars bound, Lemma 4.6 (`lem:find`), Theorem 4.1 (`thm:correctness`), Lemma 3.3 across outer stages, and the Theorem 4.5 iteration bound.
- `Papers/arxiv-2411.01810/NashWelfare.lean` — unconditional proof of Lemma A.1 (`lem:id`, BKV18 Lemma 3.4) and the `e^{1/e}`-NSW approximation on Hall instances.
- `Papers/arxiv-2411.01810/HallReduction.lean` — multiplicative Bellman–Ford MBB prices and the Section 2.2 Hall-deficiency decomposition (`hallDecomp_properties`, `isEF1_fPO_nsw_of_hallDecomp`, `thm_main_and_nash_real`) removing both `IsValidInstance` and `SatisfiesHallCondition` for arbitrary nonnegative real additive valuations.
- `Papers/arxiv-2411.01810/BitComplexity.lean` — MBB-graph path cancellation, per-iteration additive rational bit-length growth (`length_encRat_priceIncreaseStep_le`, `length_encRat_findSolutionStep_iter_le`, `length_encRat_initPriceForNew_le`), and exact `ℚ → ℝ` order-field transfer.
- `Papers/arxiv-2411.01810/ListDefs.lean` — list-based rational matrix representation (`IsValidMatrix`, `isValidMatrixB`, `matrixToValuation`), Hall checks (`isValidPrefixHallB`, `isValidHallMatrixB`), `StateRel`, and executable Algorithms 1–3.
- `Papers/arxiv-2411.01810/ListCorrectness.lean` — state-for-state correspondence between executable list Algorithms 1–3 and the mathematical algorithms (`stateRel_findSolutionStepList`, `mainAlgorithmListAux_spec`) plus closed-form polynomial price bit-length bound `stageBitBound`.
- `Papers/arxiv-2411.01810/GeneralList.lean` — executable Section 2.2 Hall-deficiency reduction (`generalAlgorithmList`) and full correctness theorem `generalAlgorithmList_spec`.
- `Papers/arxiv-2411.01810/StepPolyTime.lean` — matrix/state encodings, composition-form polynomial-time combinators, matrix/Hall validity checker certificates, and the per-iteration `FindSolution` step certificate (`findSolutionStepList_polyTime`).
- `Papers/arxiv-2411.01810/PolyTime.lean` — multi-tape Turing-machine polynomial-time certificates (`mainAlgorithmList_polyTime`, `generalAlgorithmList_polyTime`), Theorem 4.5, Theorem 1.1, Theorem 1.2, and the Example 2.3 joint-hypothesis non-vacuity witness (`example23_joint_witness`).

## Formalized Results

| Paper claim (`main.tex`) | Lean declaration (`Papers.arxiv_2411_01810.*`) | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (`thm:main`, `main.tex:137`) | `thm_main` (plus real-valued existence `thm_main_and_nash_real`) | `PolyTime.lean`, `HallReduction.lean` |
| Theorem 1.2 (`thm:nash`, `main.tex:143`) | `thm_nash` (plus Hall case `thm_nash_of_hall` and real case `thm_main_and_nash_real`) | `PolyTime.lean`, `NashWelfare.lean`, `HallReduction.lean` |
| Proposition 2.1 (`prop:first`, `main.tex:236`) | `prop_first_welfare` | `Defs.lean` |
| Observation 2.2 (`ob:pEF1`, `main.tex:263`) | `isPriceEnvyFree1_iff` | `Defs.lean` |
| Example 2.3 (`main.tex:282`) | `exampleVal`, `exampleAlloc`, `examplePrice`, `example_mbbSets`, `example_minSpender_and_maxViolator`, `example_valid_and_hall`, `example23_joint_witness` | `Defs.lean`, `PolyTime.lean` |
| Lemma 2.4 (`lem:pEF1`, `main.tex:311`) | `isEF1_and_fPO_of_pEF1_and_mbb` | `Defs.lean` |
| Observation 3.2 (`ob:hall`, `main.tex:347`) | `ob_hall_prefix` | `Algorithms.lean` |
| Algorithm 1 (`alg:1`, `main.tex:362`) | `mainAlgorithm`, `mainAlgorithmList` | `Algorithms.lean`, `ListDefs.lean` |
| Lemma 3.3 (`lem:price`, `main.tex:405`) | `lem_price_pos_and_monotone_findSolution`, `lem_price_mainAlgorithm` | `Correctness.lean`, `Termination.lean` |
| Algorithm 2 (`alg:2`, `main.tex:445`) | `findSolutionStep`, `findSolution`, `findSolutionList` | `Algorithms.lean`, `ListDefs.lean` |
| Algorithm 3 (`alg:3`, `main.tex:500`) | `transferStep`, `transferStepList` | `Algorithms.lean`, `ListDefs.lean` |
| Theorem 4.1 (`thm:correctness`, `main.tex:530`) | `thm_correctness_field`, `thm_correctness` | `Termination.lean` |
| Lemma 4.2 (`lem:mbb`, `main.tex:543`) | `lem_mbb_invariant` | `Correctness.lean` |
| Lemma 4.3 (`lem:pEF1invariant`, `main.tex:567`) | `lem_pEF1_except_last_invariant` | `Correctness.lean` |
| Corollary 4.4 (`cor:L={k}`, `main.tex:649`) | `cor_minSpenderSet_eq_singleton_last` | `Correctness.lean` |
| Theorem 4.5 (`thm:termination`, `main.tex:685`) | `thm_termination_iteration_bound`, `thm_termination_polyTime` | `Termination.lean`, `PolyTime.lean` |
| Lemma 4.6 (`lem:find`, `main.tex:706`) | `lem_findSolution_terminates` | `Termination.lean` |
| Lemma A.1 (`lem:id`, `main.tex:805`) | `lem_id_ef1_nsw_approx` | `NashWelfare.lean` |

## Verification

Built and checked cleanly with zero `sorry`s, zero warnings, and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe module-system Papers.arxiv_2411_01810
lake exe axioms --module Papers.arxiv_2411_01810
lake exe runLinter --no-build
```
