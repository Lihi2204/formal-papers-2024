# Parking Functions and Łukasiewicz Paths

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thomas Selig and Haoyue Zhu, *Parking functions and Łukasiewicz paths* (`arXiv:2403.17438`, *Discrete Mathematics Letters* 14 (2024), 77–84), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Parking functions and Łukasiewicz paths*
- **Author(s)**: Thomas Selig, Haoyue Zhu
- **Copyright**: Copyright © 2024 Thomas Selig, Haoyue Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.17438 (`arXiv:2403.17438v2`; `SOURCE_LICENSE.txt` records `arXiv:2403.17438` without a `vN` revision suffix; version of record in *Discrete Mathematics Letters*, 14: 77–84 (2024)); DOI: https://doi.org/10.47443/dml.2024.070
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope & Foundations

All definitions, propositions, lemmas, algorithms, theorems, remarks, and concrete examples in Sections 1–3 of `arXiv:2403.17438` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2403_17438`:

- Cars and parking spots in $\{1, \dots, n\}$ are indexed zero-based in `Fin n` (`pᵢ = (p i : ℕ) + 1`), built on the canonical parking-function and lattice-path carriers `Combinatorics.IsParkingFunction`, `Combinatorics.parkingOutcome`, `Combinatorics.carDisplacement`, `Combinatorics.totalDisplacement`, `Combinatorics.prefCount`, `Combinatorics.IsUnitIntervalParkingFunction`, `LukasiewiczPath`, `MotzkinPath`, `ProbabilityTheory.IsRootedOrderedTree`, and `DyckWord`.
- Both the sequential linear-probing parking process (`parkSpot?`, `parkPrefix`, `parkCar?`, `classicalOutcome`, `parkingOutcome`, `carDisplacement`, `totalDisplacement`, `maxDisplacement`) and the multiplicity-offset map (`pfToLuk`), its inverse replication algorithm (`lukToPF`), the main statistic-preserving bijection (`incPFEquivLuk`, `thm_bij_pf_luk`), the step-labelling partition bijection (`lukasiewiczStepLabellingEquivFiber`, `parkingFunctionEquivSigmaStepLabelling`), the general surjection and permutation-fiber theorem (`pfToLuk_surjective`, `totalDisplacement_eq_area_pfToLuk`, `pfToLuk_fiber_eq_range_perm`), and all three specialisations in Section 3 (Motzkin, prime, and unit-interval parking functions) are proved with zero `sorry`s.

## Module Structure

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2403_17438.lean`](Papers/arxiv_2403_17438/) | Overview | Root export importing all seven formalization modules |
| [`ParkingOutcome.lean`](Papers/arxiv_2403_17438/ParkingOutcome.lean) | Section 1.1 | Sequential linear-probing parking process on canonical `Combinatorics` carriers (`parkSpot?`, `parkPrefix`, `parkCar?`, `classicalOutcome`, `parkingOutcome`), characterization equivalences (`tfae_parkingFunction`), outcome monotonicity (`parkingOutcome_of_nonDecreasing`), displacement statistics (`carDisplacement`, `totalDisplacement`, `maxDisplacement`), permutation invariance of total displacement, and Example 1.1 |
| [`DyckBijection.lean`](Papers/arxiv_2403_17438/DyckBijection.lean) | Section 1.1 | Classical bijection `incPFEquivDyckWord` between non-decreasing parking functions and Dyck words, Catalan enumeration (`catalan n`), lattice-square area equality (`totalDisplacement_eq_dyckSquareArea`), and Example 1.2 |
| [`LukasiewiczStats.lean`](Papers/arxiv_2403_17438/LukasiewiczStats.lean) | Section 1.2 | `(k + 1, k)` lattice-path vertex representation (`lukPathVertex`), height (`lukHeight`) and trapezium area (`lukStepArea`, `lukArea`), plane-tree DFS encoding (`orderedTreeEquivLukasiewicz`, `card_lukasiewiczPath_eq_catalan`), and Figures 3 and 4 benchmark paths |
| [`LukasiewiczFamilies.lean`](Papers/arxiv_2403_17438/LukasiewiczFamilies.lean) | Section 3 | Prime Łukasiewicz paths (`IsPrimeLukasiewiczPath`, `PrimeLukasiewiczPath`, `primeLukEquivPredLuk`, `card_primeLukasiewiczPath`), `$1$-Motzkin` paths (`OneMotzkinPath`, `oneMotzkinEquivHeightLeOne`, `oneMotzkinEquivFinset`, `card_oneMotzkinPath`), and Figure 7 benchmark path |
| [`MainBijection.lean`](Papers/arxiv_2403_17438/MainBijection.lean) | Section 2 | Multiplicity-offset map `pfToLuk`, excess-cars prefix-height identity (`prefixHeight_pfToLuk_eq_card_sub`), inverse replication algorithm `lukToPF` and graphical step-crossing characterization (`lukToPF_apply_eq_iff`), main statistic-preserving bijection `incPFEquivLuk` and `thm_bij_pf_luk` (`totalDisplacement_eq_area_pfToLuk_of_monotone`, `maxDisplacement_eq_height_pfToLuk`), Dyck-word comparison (`equivDyckWord_incPFEquivLuk_toList`), and general height bound (`height_pfToLuk_le_maxDisplacement`) |
| [`GeneralSurjection.lean`](Papers/arxiv_2403_17438/GeneralSurjection.lean) | Section 2 | Step-labelling partition bijection (`LukasiewiczStepLabelling`, `lukasiewiczStepLabellingEquivFiber`, `parkingFunctionEquivSigmaStepLabelling`), general surjection (`pfToLuk_surjective`, `totalDisplacement_eq_area_pfToLuk`, `pfToLuk_fiber_eq_range_perm`, `thm_surj_PF_luk`), and `Fin 12` benchmarks from Example 2.1 and Remark 2.3 |
| [`Specialisations.lean`](Papers/arxiv_2403_17438/Specialisations.lean) | Section 3 | Motzkin parking functions (`incMotzPFEquivMotzkinPath`, `Nat.motzkin n`), breakpoints and prime parking functions (`isBreakpoint_iff_prefixHeight_pfToLuk_eq_zero`, `incPrimePFEquivPrimeLuk`, `incPrimePFEquivPredIncPF`, `catalan (n - 1)`), unit-interval parking functions on canonical `Combinatorics.IsUnitIntervalParkingFunction` (`isUnitIntervalParkingFunction_iff_outcome_mem`, `incUPFEquivOneMotzkin`, `2 ^ (n - 1)`), and the `Fin 3` non-permutation-invariance counterexample |
