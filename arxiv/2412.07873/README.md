# Lucky Cars and Lucky Spots in Parking Functions (`arXiv:2412.07873v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Steve Butler, Kimberly Hadaway, Victoria Lenius, Preston Martens, and Marshall Moats, *Lucky cars and lucky spots in parking functions* (`arXiv:2412.07873v1`).

## Source & Attribution

- **Title**: *Lucky cars and lucky spots in parking functions*
- **Author(s)**: Steve Butler, Kimberly Hadaway, Victoria Lenius, Preston Martens, Marshall Moats
- **Copyright**: Copyright © 2024 Steve Butler, Kimberly Hadaway, Victoria Lenius, Preston Martens, Marshall Moats (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.07873 (`arXiv:2412.07873v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Indexing convention**: The paper uses `1`-indexed cars and spots in $\{1, \dots, n\}$, whereas the formalization uses canonical `0`-indexed `Fin n` coordinates (`i_paper = i.1 + 1`, `j_paper = j.1 + 1`).
- **Scope notes**:
  - Every numbered definition, observation, lemma, proposition, theorem, and corollary across Sections 1–4 of `lucky.tex` is formalized and proved under standard Lean axioms.
  - Conjecture 3.1 (the conjectured general formula for $\sum_{i=1}^n q_n(i, j)$ and its asymptotic constant) is formalized as the `Prop` predicate `Papers.arxiv_2412_07873.LuckySpotColumnConjecture` in `Papers/arxiv_2412_07873/BorderAndSpots.lean`.
  - The unnumbered displayed case-analysis formulas for $\sum_{i=1}^n q_n(i, j)$ at $j = 3, 4, 5$ and all exact asymptotic limits $\rho_j$ in Table 2 ($1 \le j \le 5$) are formalized and proved under standard Lean axioms across `BorderAndSpots.lean` ($j = 1, 2$) and `HigherLuckySpots.lean` ($j = 3, 4, 5$); Remark 4.1 (Narayana numbers for Dyck paths and weakly-decreasing parking functions) is formalized and proved in `DyckPeaks.lean` and `WeaklyDecreasing.lean`.
  - The numerical tables (Tables 1, 2 numerical approximations, and 3) and the open Question 3.1 are omitted/open.

## Module Structure

| Module | Sections | Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2412_07873/ParkingProcess.lean` | §§1, 3 | Sequential greedy parking, partial parking functions, `parkedSpot`, `IsLuckyCar`, `IsLuckySpot`, lucky-car/lucky-spot bijection and moment equality, Figure 1 benchmark, `q_n(i, j)` |
| `Papers/arxiv_2412_07873/CircularParking.lean` | §§2, 3 | Circular greedy parking on `ZMod (t + 1)`, cyclic shift uniqueness, Proposition 3.1 (`(t + 1 - s)(t + 1)^{s - 1}`) |
| `Papers/arxiv_2412_07873/PollakEnumeration.lean` | §2 | Theorem 2.1 (generalized Pollak enumeration for disjoint lucky/unlucky car sets `L`, `U`) |
| `Papers/arxiv_2412_07873/GeneratingPolynomial.lean` | §2 | Corollary 2.1 (`f(x)`), equation `(1)` (`c_k`), and closed forms `c_1`, `c_n`, `c_2`, `c_{n-1}` |
| `Papers/arxiv_2412_07873/PollakMoments.lean` | §2 | Proposition 2.1 (falling-factorial moments), mean `n(n+3)/(2(n+1))`, variance, and standard deviation |
| `Papers/arxiv_2412_07873/BorderAndSpots.lean` | §3 | Lemma 3.1 (bottom/top/right/left borders), Corollary 3.1, Observations 3.1–3.2, Theorem 3.1 (`j = 2` column sum), asymptotic limits for `j = 1, 2`, Conjecture 3.1 |
| `Papers/arxiv_2412_07873/LuckySpotReduction.lean` | §3 | Binomial cancellation identities, prefix-restriction predicates (`prefCountOK`, `hasLuckyLastSpot`, `validSpotWords`), and fiber decomposition `luckySpotCount_eq_sum_validSpotWords` |
| `Papers/arxiv_2412_07873/LuckySpotPrefix.lean` | §3 | Prefix truncation `luckyPrefixCount`, failing-word inclusion-exclusion, and master column-sum identity `luckySpotCount_master_rat` |
| `Papers/arxiv_2412_07873/HigherLuckySpots.lean` | §3 | Bitmask DP evaluation of `luckyPrefixCount` ($m \le 4$), unnumbered column sums for `j = 3, 4, 5`, and Table 2 asymptotics for `j = 3, 4, 5` |
| `Papers/arxiv_2412_07873/LatticePaths.lean` | §4 | Above-diagonal East–North lattice paths, reflection principle (Lemma 4.2), `NorthEastDyckPath n ≃ DyckWord` |
| `Papers/arxiv_2412_07873/DyckBijection.lean` | §4 | Geometric bijections between Dyck paths and weakly-increasing / weakly-decreasing parking functions, Catalan enumeration, Figure 2 benchmarks |
| `Papers/arxiv_2412_07873/DyckPeaks.lean` | §4 | Dyck path peaks `HasPeakAt`, Figure 3 characterization, anti-diagonal reflection `antiDiagReflect`, peak-splitting equivalence `peakSplitEquiv`, Remark 4.1 (Narayana counts for Dyck paths) |
| `Papers/arxiv_2412_07873/WeaklyIncreasing.lean` | §4.1 | Definition 4.2 (`q_n^i`), Lemma 4.1 (`C_{i-1} C_{n-i+1}`), Corollary 4.1 (`3n/(n+2)`), minimality of lucky spots under weakly-increasing order |
| `Papers/arxiv_2412_07873/WeaklyDecreasing.lean` | §4.2 | Definition 4.2 (`q_n^d`), maximality under weakly-decreasing order, Lemma 4.3, anti-diagonal symmetry, Corollary 4.2, Theorem 4.1 ($\sum_{k=0}^{n-j} C_{n-1-k} C_k$), Theorem 4.2 (`(n+1)/2`), Remark 4.1 (Narayana counts for weakly-decreasing parking functions) |

## Main Results Correspondence

| Paper Reference (`lucky.tex`) | Lean Declaration (`Papers.arxiv_2412_07873.*`) |
|:--- |:--- |
| Definition 1.1 (Parking function) | `Combinatorics.IsParkingFunction`, `isPartialParkingFunction_iff_isParkingFunction` |
| Definition 1.2 (Lucky car / spot) | `IsLuckyCar`, `luckyCars`, `IsLuckySpot`, `luckySpots` |
| Observation 1.1 (Equal counts & moments) | `card_luckyCars_eq_card_luckySpots`, `expectation_pow_card_luckyCars_eq_luckySpots` |
| Theorem 2.1 (Generalized Pollak) | `mul_card_pollakSubsetPF`, `card_pollakSubsetPF_rat`, `card_pollakSubsetPF_of_lt` |
| Corollary 2.1 (`f(x)`) | `luckyCarGenPoly`, `luckyCarGenPoly_eq_sum_Icc` |
| Equation `(1)` & `c_1, c_n, c_2, c_{n-1}` | `luckyCarDistCount_eq_iteratedDeriv_zero`, `luckyCarDistCount_eq_sum_powersetCard`, `luckyCarDistCount_one`, `luckyCarDistCount_self`, `luckyCarDistCount_two`, `luckyCarDistCount_pred` |
| Proposition 2.1 (Factorial moments) | `expectation_descFactorial_luckyCars`, `expectation_descFactorial_luckySpots` |
| Section 2 Mean, Variance & Std. Dev. | `luckyCarsMean_eq`, `luckyCarsVariance_eq`, `luckyCarsStdDev_eq` |
| Definition 3.1 (`q_n(i, j)`) | `luckyCarSpotCount` |
| Proposition 3.1 (Partial parking functions) | `card_partialParkingFunctions_rat`, `card_partialParkingFunctions` |
| Lemma 3.1 (Border formulas for $q_n(i, j)$) | `luckyCarSpotCount_last_car`, `luckyCarSpotCount_zero_car`, `luckyCarSpotCount_last_spot`, `luckyCarSpotCount_zero_spot_rat` |
| Corollary 3.1 (Lucky-car row sums) | `luckyCarCount_eq_rat`, `luckyCarCount_eq` |
| Observation 3.1 (First spot lucky) | `luckySpotCount_zero`, `sum_luckyCarSpotCount_zero` |
| Theorem 3.1 (Second lucky spot count) | `luckySpotCount_one_rat`, `four_mul_luckySpotCount_one` |
| Section 3 Unnumbered Column Sums ($j = 3, 4, 5$) | `luckySpotCount_two_rat`, `three_mul_luckySpotCount_two`, `luckySpotCount_three_rat`, `eight_mul_luckySpotCount_three`, `luckySpotCount_four_rat`, `thirty_mul_luckySpotCount_four` |
| Table 2 Asymptotics (`j = 1, 2`) | `tendsto_luckySpotProb_zero`, `tendsto_luckySpotProb_one` |
| Table 2 Asymptotics (`j = 3, 4, 5`) | `tendsto_luckySpotProb_two`, `tendsto_luckySpotProb_three`, `tendsto_luckySpotProb_four` |
| Conjecture 3.1 | `LuckySpotColumnConjecture` |
| Observation 3.2 (Last spot lucky) | `luckySpotCount_last`, `sum_luckyCarSpotCount_last` |
| Definition 4.1 (Dyck path) | `NorthEastDyckPath`, `northEastDyckPathEquivDyckWord`, `card_northEastDyckPath` |
| Section 4 Bijections & Catalan Counts | `dyckEquivWeaklyIncPF`, `dyckEquivWeaklyDecPF`, `card_weaklyIncParkingFunctions`, `card_weaklyDecParkingFunctions` |
| Definition 4.2 (`q_n^i`, `q_n^d`) | `weaklyIncLuckyCarSpotCount`, `weaklyDecLuckyCarSpotCount` |
| Lemma 4.1 (`q_n^i(i, j)`) | `weaklyIncLuckyCarSpotCount_eq`, `weaklyIncLuckyCarCount_eq`, `weaklyIncLuckySpotCount_eq` |
| Corollary 4.1 (`3n / (n + 2)`) | `expectation_luckyCars_weaklyInc`, `expectation_luckySpots_weaklyInc` |
| Section 4.1 Minimality | `isLuckySpot_comp_equiv_of_mem_weaklyInc`, `card_luckyCars_le_comp_equiv_of_mem_weaklyInc` |
| Section 4.2 Maximality | `luckySpots_eq_image_univ_of_mem_weaklyDec`, `card_luckyCars_comp_equiv_le_of_mem_weaklyDec` |
| Remark 4.1 (Narayana numbers) | `card_northEastDyckPath_peaks_eq_narayana`, `mul_card_northEastDyckPath_peaks`, `card_northEastDyckPath_peaks_rat`, `card_weaklyDecParkingFunctions_filter_luckyCars_eq_narayana`, `card_weaklyDecParkingFunctions_filter_luckySpots_eq_narayana` |
| Lemma 4.2 (Above-diagonal lattice path count) | `reflectBelowDiagEquiv`, `card_aboveDiagPath_eq_sub`, `card_aboveDiagPath_rat` |
| Lemma 4.3 ($q_n^d(i, j)$) | `weaklyDecLuckyCarSpotCount_eq_rat` |
| Section 4.2 Symmetry & Corollary 4.2 | `weaklyDecLuckyCarSpotCount_symm`, `weaklyDecLuckySpotCount_eq_sum_rat` |
| Theorem 4.1 (Catalan & central-binomial column sum) | `weaklyDecLuckySpotCount_eq_sum_catalan`, `weaklyDecLuckySpotCount_eq_sum_centralBinom_rat` |
| Theorem 4.2 (Expected lucky spots $(n + 1)/2$) | `sum_card_luckySpots_weaklyDec`, `expectation_luckySpots_weaklyDec`, `expectation_luckyCars_weaklyDec` |
