# Tree and Tripod Nim (`arXiv:2401.07943v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aidan Hennessey, *Tree and Tripod Nim* (`arXiv:2401.07943v1`), inside `namespace Papers.arxiv_2401_07943`.

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of Aidan Hennessey, *Tree and Tripod Nim* (`arXiv:2401.07943v1`, `main.tex`), together with compiling counterexamples and amended formulations.

### 1. Exterior Coordinate Bound in the Proof of the Periodicity Theorem

- **Source location**: `main.tex`, Section 4, proof of Theorem 5 (Periodicity Theorem), lines 642–648 (`arXiv:2401.07943v1`).
- **Note**: In bounding the Type-1 rays that can be shadowed by $B^*_m$, the proof states that by the $\mathcal{P}$-Completion Lemma, any world $\mathcal{P}$-position $p = l_W^{-1}(a_1, a_2, \dots, a_d)$ satisfies
  $$a_i \le 1 + \sum_{j \ne i} a_j,$$
  and applies this inequality at points $p = l_W^{-1}(k, n, a_3, \dots, a_d)$ with $0 \le n \le N + m\pi$ (including the exterior case $n = 0$). While this bound holds for all interior positions ($a_j > 0$ for every $j$), it fails at exterior positions where exhausting a leaf ($n = 0$) exposes an internal vertex of positive fixed stack size $s$, which then contributes $s$ to the leaf sum along the remaining variable coordinate.
- **Lean counterexample**: In [Periodicity.lean](Papers/arxiv_2401_07943/Periodicity.lean), `exists_exterior_isP_not_coord_le_one_add_sum_erase` exhibits the 3-stack End-Nim tree world `endNim3Center2World` (`SimpleGraph.pathGraph 3`, fixed center stack size `2`), where the exterior position at lattice coordinates `![2, 0]` reduces to two-stack Nim `(2, 2)` and is therefore a $\mathcal{P}$-position, yet $a_0 = 2 > 1 + 0 = 1$.
- **Formalization**:
  - `NimWorld.coord_le_one_add_sum_erase_of_isP_interior` proves the stated inequality $a_i \le 1 + \sum_{j \ne i} a_j$ on all interior world $\mathcal{P}$-positions.
  - `NimWorld.coord_le_one_add_inner_add_sum_erase_of_isP` proves the uniform bound
    $$a_i \le 1 + \sum_{u} \mathrm{innerSize}(u) + \sum_{j \ne i} a_j$$
    across both interior and exterior positions of any `NimWorld`, restoring the finite window bound for Type-1 shadowed rays in Theorem 5 (`Biray.isAddPeriodic_completionSeq`).

### 2. Shift-versus-Placement Order in $D(1, n)$ and $D(k, n)$

- **Source location**: `main.tex`, Section 9.1 (lines 1217–1220) and Section 9.3 (lines 1288–1295, Figure 14 at lines 1304–1366, and line 1400), `arXiv:2401.07943v1`.
- **Note**: The summary transition rules in lines 1217–1220 for $D(1, n)$ and lines 1288–1295 for $D(k, n)$—as well as Figure 14 (lines 1304–1366) and the derived-sequence phrasing in line 1400—first shift the array left (filling the rightmost column with `0`) and then insert `1`s outside the leftmost $n$ columns (the incubator). By contrast, the derivations of Proposition 9.1 and Proposition 9.2 (lines 1258, 1273), the array-barrier correspondence (Figure 13 and lines 1398–1402), Theorem 7, and stability preservation in Proposition 9.3 require placing `1`s into columns $\ge n$ *before* shifting left (equivalently into columns $\ge n - 1$ after shifting left). Under the literal shift-first order (`SeedOne.stepAfterShift` and `Seed.stepAfterShift`), a newly placed `1` at column $n$ remains at column $n$ instead of entering the right edge of the incubator at column $n - 1$, breaking both Theorem 7 and stability preservation.
- **Lean counterexamples**: In [SeedDynamics.lean](Papers/arxiv_2401_07943/SeedDynamics.lean):
  - `SeedOne.minimalPeriod_stepAfterShift_zero_one` shows that in $D(1, 1)$ under `SeedOne.stepAfterShift`, `(0 : SeedOne 1)` has minimal period `4`, which does not divide $2 \cdot 1 = 2$.
  - `Seed.not_isStable_stepAfterShift_of_isStable` shows that for all $k, n > 0$, no stable seed in $D(2k, n)$ remains stable after a single step of `Seed.stepAfterShift` (column $n - 1$ of the derived sequence drops from $k$ to $k - 1$).
- **Formalization**: Formalizing the transition as placement at columns $\ge n$ followed by left-shift (`SeedOne.step` and `Seed.step`) matches the array realization theorems (`mexBandSeedOne_step`, `mexBandSeedEight_step` in [ArrayBands.lean](Papers/arxiv_2401_07943/ArrayBands.lean)), yields `SeedOne.exists_eventual_period_dvd_two_mul` and `SeedOne.minimalPeriod_step_dvd_two_mul` (Theorem 7), and preserves stability under consecutive band assumptions.

### 3. Non-Stable Periodic Orbits in Unconstrained $D(8, 4n)$

- **Source location**: `main.tex`, Section 9.3, Remark 9.1 and Proposition 9.3 (lines 1388–1394), `arXiv:2401.07943v1`.
- **Note**: Remark 9.1 asserts that the Band Induction Conjecture implies every periodic orbit of $D(8, 4n)$ consists entirely of stable seeds, and Proposition 9.3 states the converse. However, every stable seed in $D(8, 4n)$ has total Hamming weight $4(4n) + 4(4 - 1)/2 = 16n + 6$, which is even (`Seed.hasEvenWeight_of_isStable_eight_four_mul`), whereas the unconstrained dynamical system $D(8, 4)$ also possesses periodic orbits of odd Hamming weight.
- **Lean counterexample**: In [SeedDynamics.lean](Papers/arxiv_2401_07943/SeedDynamics.lean), `exists_periodic_not_isStable_seed_eight_four` verifies that `oddPeriodicSeed : Seed 8 4` lies on a periodic orbit of `Seed.step` of period `240` (`isPeriodicPt_oddPeriodicSeed`) with odd total Hamming weight `21` (`oddPeriodicSeed_totalWeight`), so `¬ Seed.IsStable (k := 4) oddPeriodicSeed`.
- **Formalization**: In [ArrayBands.lean](Papers/arxiv_2401_07943/ArrayBands.lean), `mexBandSeedEight_parity` proves that every seed realized by `tripodMexArray` satisfies equal row-weight parity (`Seed.HasEqualRowParity`) and even total Hamming weight (`Seed.HasEvenWeight`), both of which are preserved by `Seed.step`. Restricting the hypothesis of Proposition 9.3 to periodic seeds with `s.HasEqualRowParity` and `s.HasEvenWeight` preserves `hasMexBand_add_four_of_periodic_isStable` and `bandInductionConjecture_of_periodic_isStable`, matching the converse `isStable_mexBandSeedEight_of_hasMexBand_add_four`.

### 4. Parameter Convention in Conjecture 2 for $D(3, n)$

- **Source location**: `main.tex`, Section 9.3, Conjecture 2 and Remark 9.2 (lines 1406–1414), `arXiv:2401.07943v1`.
- **Note**: Conjecture 2 states that every periodic orbit of $D(3, n)$ has a period dividing $2(4n)(4n + 1)$. In the preceding discussion on line 1406, $4n$ is the radius of a band in the array (corresponding to rows $8n, 8n + 1$), whereas in $D(3, n)$ the parameter $n$ itself is the band radius (incubator length $n$, total width $2n + 3$), so the intended bound is $2n(n + 1)$.
- **Lean counterexample**: In [SeedDynamics.lean](Papers/arxiv_2401_07943/SeedDynamics.lean), `counterexample_dThree_four_period` proves that starting from `(0 : Seed 3 4)` in $D(3, 4)$, `limitSeedThreeFour = Seed.step^[16] 0` satisfies both `HasEqualRowParity` and `HasEvenWeight` and lies on a periodic orbit of minimal period `40`, which does not divide $2(4 \cdot 4)(4 \cdot 4 + 1) = 544$ (whereas $40 \mid 2 \cdot 4 \cdot (4 + 1) = 40$).
- **Formalization**: `PostBandThreePeriodConjecture` states the period-divisibility conjecture for $D(3, n)$ ($n > 0$) with divisor $2n(n + 1)$, from which `PostBandThreePeriodConjecture.minimalPeriod_dvd_four_mul` ($n = 4m$, divisor $2(4m)(4m + 1)$) and `PostBandThreePeriodConjecture.minimalPeriod_dvd_four_mul_add_one` ($n = 4m + 1$, divisor $2(4m + 1)(4m + 2)$) follow immediately.

## Source & Attribution

- **Title**: *Tree and Tripod Nim*
- **Author(s)**: Aidan Hennessey
- **Copyright**: Copyright © 2024 Aidan Hennessey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.07943 (`arXiv:2401.07943v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- Every definition, lemma, proposition, theorem, corollary, and proof from Sections 1–9 of `arXiv:2401.07943v1` (`main.tex`) is proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems.
- The two open conjectures in Section 9.3 are formalized as explicit `Prop` predicates:
  - Conjecture 1 (**Band Induction Conjecture**): `BandInductionConjecture`, together with the conditional proof `bandInductionConjecture_of_periodic_isStable` (Proposition 9.3, under periodic-orbit stability in $D(8, 4n)$ for equal-row-parity, even-weight seeds) and its converse `isStable_mexBandSeedEight_of_hasMexBand_add_four` on realized array trajectories.
  - Conjecture 2 (**$D(3, n)$ Period Conjecture**): `PostBandThreePeriodConjecture` (stated with the $2n(n + 1)$ bound matching band radius $n$), together with the explicit period-`40` orbit verification `counterexample_dThree_four_period` in $D(3, 4)$.
- Empirical computations reported in the preprint—specifically the heuristic period table (`Table 3`), the computational search up to center `40` in Section 7.2, and external OEIS references in Remark 8.1—are non-theorem numerical observations in the source and are not formalized as theorems; all mathematically proved period and equivalence claims (rows `0..7` of centers `2` and `5`, center-`(2, 5)` equivalence on `[8, ∞)³`, trivial-center row periods `2 ^ d.size`, non-equivalence of centers `1` and `2`, and explicit `D(3, 4)` and `D(8, 4)` orbits) are proved formally.
- Four statement discrepancies found in `arXiv:2401.07943v1` (the exterior coordinate bound in Section 4, transition evaluation order in Section 9, non-stable odd-weight orbits in $D(8, 4)$, and the parameter convention in Conjecture 2) are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

Root export module: [Papers/arxiv_2401_07943.lean](Papers/arxiv_2401_07943/).

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| [NimBackground.lean](Papers/arxiv_2401_07943/NimBackground.lean) | Section 1 | `nimDigraph`, `nimSum`, `not_nimDigraph_adj_of_nimSum_eq_zero`, `exists_nimDigraph_adj_nimSum_eq_zero`, `isPPosition_nimDigraph_iff`, `IsMiserePPosition`, `isMiserePPosition_nimDigraph_le_one_iff` |
| [NimDefs.lean](Papers/arxiv_2401_07943/NimDefs.lean) | Sections 2, 5 | `ForestNimPos`, `ForestNimPos.IsPlayable`, `ForestNimPos.move`, `forestNimDigraph`, `TreeNimPos`, `treeNimDigraph`, `ForestNimPos.isP_mapEmbedding_iff` |
| [PCompletion.lean](Papers/arxiv_2401_07943/PCompletion.lean) | Sections 2, 5 | `ForestRay`, `TreeRay`, `existsUnique_of_adj`, `existsUnique_sees_of_adj`, `card_seenRays`, `pCompletion`, `pCompletion_le_leafSum_add_one` (Lemma 1) |
| [Barriers.lean](Papers/arxiv_2401_07943/Barriers.lean) | Sections 3, 5 | `NimWorld`, `LatticeCoords`, `LatticeRay`, `Barrier`, `Barrier.shadow`, `Barrier.IsMiddleSet`, `IsPartialBarrierIsometry.isP_iff` (Theorem 4), `IsBarrierIsometry.isP_iff` (Theorem 2) |
| [MisereNim.lean](Papers/arxiv_2401_07943/MisereNim.lean) | Section 3 | `starMiserePos`, `misereStarWorld`, `misere_barrierIsometry`, `isMiserePPosition_nimDigraph_of_exists_gt_one`, `isMiserePPosition_nimDigraph_iff` (Theorem 3) |
| [Periodicity.lean](Papers/arxiv_2401_07943/Periodicity.lean) | Sections 4, 5 | `Biray`, `Biray.completionSeq`, `IsAddPeriodic`, `NimWorld.coord_le_one_add_sum_erase_of_isP_interior`, `exists_exterior_isP_not_coord_le_one_add_sum_erase`, `NimWorld.coord_le_one_add_inner_add_sum_erase_of_isP`, `Biray.isAddPeriodic_completionSeq` (Theorem 5) |
| [ForestGrundy.lean](Papers/arxiv_2401_07943/ForestGrundy.lean) | Section 5 | `ForestNimPos.toPGame`, `ForestNimPos.grundy`, `ForestNimPos.sum`, `ForestNimPos.grundy_sum`, `ForestNimPos.pCompletion_isolatedRay`, `TreeRay.isAddPeriodic_and_bijective_grundy_seq` (Corollary 1) |
| [MexArray.lean](Papers/arxiv_2401_07943/MexArray.lean) | Sections 6, 7 | `natMex`, `tripodMexArray`, `tripodMexArray_comm`, `tripodMexArray_eq_iff_cycle`, `tripodMexArray_diag_eq_zero_iff`, `tripodMexArray_eq_xor_of_dvd_succ`, `tripodMexArray_center_diag`, `tripodMexArray_two_lt_eight_iff_five` |
| [TripodNim.lean](Papers/arxiv_2401_07943/TripodNim.lean) | Section 6 | `endNimWorld`, `isP_endNimWorld_iff`, `tripodWorld`, `tripodCompletionPos`, `tripodCompletion`, `tripodCompletion_eq_tripodMexArray`, `tripodCompletion_eq_iff_least_available`, `isP_tripodWorld_pos_iff`, `isP_tripodWorld_six_one_seven_eight` (Example 6.1) |
| [TripodTrivial.lean](Papers/arxiv_2401_07943/TripodTrivial.lean) | Sections 7.1, 8 | `tripodWorld_one_posOf`, `subCenter_partialBarrierIsometry`, `isP_tripodWorld_all_eq_iff` (Prop 7.1), `winning_move_tripodWorld_all_eq`, `isP_tripodWorld_trivialCenter_iff` (Theorem 6), `tripodMexArray_trivialCenter_add_period`, `two_pow_size_dvd_of_tripodMexArray_trivialCenter_period` |
| [SeedDynamics.lean](Papers/arxiv_2401_07943/SeedDynamics.lean) | Section 9 | `SeedOne`, `SeedOne.step`, `SeedOne.energy`, `SeedOne.exists_eventual_period_dvd_two_mul`, `SeedOne.minimalPeriod_step_dvd_two_mul` (Theorem 7), `Seed`, `Seed.step`, `Seed.IsStable`, `Seed.placedCol?_range_of_isStable_step`, `exists_periodic_not_isStable_seed_eight_four`, `counterexample_dThree_four_period`, `PostBandThreePeriodConjecture` |
| [ArrayBands.lean](Papers/arxiv_2401_07943/ArrayBands.lean) | Sections 8, 9 | `HasMexBand`, `hasMexBand_two_four`, `hasMexBand_five_four`, `even_of_tripodMexArray_add_period`, `mexBandSeedOne`, `exists_even_period_dvd_two_mul_of_hasMexBand`, `center_le_of_hasMexBand_four_mul`, `mexBandSeedEight`, `mexBandSeedEight_parity`, `BandInductionConjecture`, `bandInductionConjecture_of_periodic_isStable` (Prop 9.3), `isStable_mexBandSeedEight_of_hasMexBand_add_four` |
| [TripodEquiv.lean](Papers/arxiv_2401_07943/TripodEquiv.lean) | Section 7.2 | `geLowerBarrier`, `two_five_barrierIsometry`, `isP_tripodWorld_two_iff_five`, `NearlyEquivalent`, `nearlyEquivalentEquiv`, `nearlyEquivalent_trivialCenters`, `nearlyEquivalent_two_five`, `not_nearlyEquivalent_one_two` |
