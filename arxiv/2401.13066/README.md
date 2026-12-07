# Predictability and Randomness (`arXiv:2401.13066v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Lenhart K. Schubert, *Predictability and Randomness*
(`arXiv:2401.13066v1`, `cs.IT` / `math.IT`, 2024).

## Source & Attribution

- **Title**: *Predictability and Randomness*
- **Author(s)**: Lenhart K. Schubert
- **Copyright**: Copyright © 2024 Lenhart K. Schubert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.13066 (`arXiv:2401.13066v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2401_13066` and are re-exported by
`Papers/arxiv_2401_13066.lean`:

- `Papers/arxiv_2401_13066/Defs.lean`: Core definitions for Sections 2–5 (`flipLast`, `prefixFlip`,
  `IsDyadicRat`, `IsPredictor`, `surplusProb`, `IsAdditivePredictor`, `IsSeqDistribution`,
  `uniformDistribution`, `Underlies`, `IsIncrementable`, `IsIncrementablePredictor`,
  `IsRecursiveRealFn`, `IsRecursivePredictor`, `IsRecursiveSeqDist`, `condLowerBound`,
  `condUpperBound`, `condProb1`, `condProb2`, `wordRedundancyEReal`, `seqRedundancy`,
  `IsOptimalFor`, `IsQuasipredictable`, `IsMLSeqTestFor`, `IsMLSeqTest`, `criticalLevel`,
  `IsMLRandomRel`, `IsMLRandom`, `IsUniversalPredictor`, `IsOptimalUniversalPredictor`,
  `IsGrowthFunction`, `IsSchnorrRandomRel`, `IsSchnorrRandom`, `IsWeaklyOptimalFor`,
  `IsPredictable`, `IsBinaryMartingale`, `IsRationalComputableDist`, `condProbIntervalCount`,
  `confirmedCondProbCount`, `confirmedCondProbRatio`, `IsProcess`, `IsProcessEncoding`,
  `solomonoffPredictor`, `IsSolomonoffPredictor`, `IsUniversalProcess`,
  `IsBinaryComputableDist`, `IsEndlessProcess`, `IsReducedEncoding`).
- `Papers/arxiv_2401_13066/Predictors.lean`: Predictor and distribution API, bridges to
  `Computability.IsLeftComputableReal` and `Computability.cauchyRepReal.IsComputablePoint`,
  and **Theorem 1(a)–(b)**.
- `Papers/arxiv_2401_13066/ConditionalBounds.lean`: **Theorem 2** (sharp conditional probability
  bounds), **Theorem 3(a)**, positive-denominator **Theorem 3(b)**, inductive identity for
  **Theorem 4**, and joint non-vacuity witness.
- `Papers/arxiv_2401_13066/ConditionalCounterexamples.lean`: Zero-denominator counterexamples for
  **Theorem 3(b)** and non-incrementability of `p'(x, y)` and `p''(x, y)` (**Theorem 4**).
- `Papers/arxiv_2401_13066/WeightedTestPredictors.lean`: Weighted test predictors and universal
  sequential word test construction for Section 3.
- `Papers/arxiv_2401_13066/MartinLofRandomness.lean`: **Theorem 5** (Levin), **Corollaries 1–3**,
  **Theorem 6**, **Corollary of Theorem 6**, and **Theorem 7** (including `IsUniversalMLSeqTest`
  and explicit universal-test limit constructions).
- `Papers/arxiv_2401_13066/UniversalPredictor.lean`: **Lemma 1**, **Theorem 8**, and **Theorem 9**.
- `Papers/arxiv_2401_13066/OptimalRedundancy.lean`: **Corollary of Theorem 8**, redundancy form of
  **Theorem 9**, and equivalence to `Computability.IsMartinLofRandom`.
- `Papers/arxiv_2401_13066/SchnorrTestApprox.lean`: Computable tree-cut predictor construction
  for the backward direction of Theorem 10.
- `Papers/arxiv_2401_13066/SchnorrRandomness.lean`: **Lemma 2**, **Theorem 10**, **Corollary of
  Theorem 10**, alternative martingale characterization, and relative randomness existence.
- `Papers/arxiv_2401_13066/RationalPredictionLLN.lean`: **Theorem 11** (law of large numbers for
  weakly optimal rational-computable distributions) and non-vacuity witness.
- `Papers/arxiv_2401_13066/Solomonoff.lean`: **Theorem 12** and **Corollary of Theorem 12**.
- `Papers/arxiv_2401_13066/EndlessProcesses.lean`: Universal process existence, reduced-encoding
  identity, and backward direction of Theorem 13.
- `Papers/arxiv_2401_13066/DyadicBranchPartition.lean`: Computable distinct-length dyadic
  branch partitioning algorithm.
- `Papers/arxiv_2401_13066/BinaryComputableProcesses.lean`: **Theorem 13** (Willis /
  Zvonkin–Levin), **Corollaries 1–2**, and non-vacuity witness.

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2401_13066.*`) |
|---|---|
| Theorem 1(a) (`main.tex:494`) | `incrementable_seqDist_isRecursive` |
| Theorem 1(b) (`main.tex:495-496`) | `recursivePredictor_exists_seqDist_ge` |
| Theorem 2 (`main.tex:564-580`) | `condProb_bounds_of_predictor_le_seqDist`, `condLowerBound_attained_of_predictor`, `condUpperBound_attained_of_predictor`, `condProb_bounds_sharp` |
| Theorem 3 (`main.tex:619-622`) | `condLowerBound_incrementable`, `condUpperBound_decrementable`, `condUpperBound_not_decrementable_at_zero_denom` |
| Theorem 4 (`main.tex:650-656`) | `condProb2_append_singleton_of_predictor`, `not_incrementable_condProb1`, `not_incrementable_condProb2` |
| Theorem 5 (`main.tex:781-783`) | `isMLRandomRel_iff_isOptimalFor`, `isOptimalFor_iff_sub_le` |
| Corollary 1 of Th. 5 (`main.tex:879-880`) | `isMLRandom_iff_not_isQuasipredictable` |
| Corollary 2 of Th. 5 (`main.tex:891-897`) | `exists_universalMLSeqTest`, `universalPredictor_of_isUniversalMLSeqTest`, `exists_universalPredictor` |
| Corollary 3 of Th. 5 (`main.tex:900-901`) | `IsUniversalPredictor.pos` |
| Theorem 6 (`main.tex:916`) | `not_exists_recursive_universalPredictor` |
| Corollary of Th. 6 (`main.tex:950`) | `not_exists_incrementable_universal_seqDist` |
| Theorem 7 (`main.tex:977-987`) | `exists_additive_near_optimal_predictor` |
| Lemma 1 (`main.tex:1027-1032`) | `exists_subadditive_enum_incrementablePredictors` |
| Theorem 8 (`main.tex:1103-1106`) | `exists_optimalUniversalPredictor` |
| Corollary of Th. 8 (`main.tex:1129-1134`) | `isMLRandomRel_iff_abs_redundancy_sub_bounded`, `isMLRandomRel_iff_real_abs_redundancy_sub_bounded`, `isMLRandom_iff_abs_redundancy_bounded`, `isMLRandom_iff_real_abs_redundancy_bounded` |
| Theorem 9 (`main.tex:1154-1155`, `1183-1188`) | `computable_iff_exists_two_inv_pow_le_of_optimalUniversalPredictor`, `computable_iff_tendsto_pos_of_optimalUniversalPredictor`, `computable_iff_exists_redundancy_ge_sub_of_optimalUniversalPredictor` |
| Lemma 2 (`main.tex:1281-1286`) | `sum_prefixFree_mlTest_growth_le` |
| Theorem 10 (`main.tex:1298-1300`) | `isSchnorrRandomRel_iff_isWeaklyOptimalFor` |
| Corollary of Th. 10 (`main.tex:1398-1399`, `1404-1436`) | `isSchnorrRandom_iff_not_isPredictable`, `isPredictable_iff_exists_recursive_binaryMartingale`, `isSchnorrRandom_iff_not_exists_recursive_binaryMartingale` |
| Theorem 11 (`main.tex:1499-1514`) | `weaklyOptimal_condProb_frequency_bounds`, `weaklyOptimal_condProb_frequency_bounds_from_one` |
| Theorem 12 (`main.tex:1652-1653`) | `isIncrementablePredictor_iff_isSolomonoffPredictor` |
| Corollary of Th. 12 (`main.tex:1719-1726`) | `isOptimalUniversalPredictor_of_isUniversalProcess`, `exists_universalProcess` |
| Theorem 13 (`main.tex:1769-1770`) | `isBinaryComputableDist_iff_exists_isEndlessProcess`, `isBinaryComputableDist_iff_exists_dyadic_pair` |
| Corollary 1 of Th. 13 (`main.tex:1819-1821`) | `isBinaryComputableDist_iff_exists_endless_recursiveProcess`, `isBinaryComputableDist_iff_exists_endless_totalComputableProcess` |
| Corollary 2 of Th. 13 (`main.tex:1888-1893`) | `isBinaryComputableDist_iff_exists_endless_recursiveProcess_unique_reducedEncoding` |

## Formalization Notes

- **Theorem 3(b) at zero denominator (`main.tex:619-632`, `arXiv:2401.13066v1`)**: Under the
  paper's `0 / 0 = 0` convention (`main.tex:560`), when `1 - ∑ i ∈ Finset.Icc 1 v.length,
  p (prefixFlip v i) = 0`, the upper bound `condUpperBound p v w` equals `0` and is not
  approachable from above by a computable nonincreasing rational sequence
  (`Papers.arxiv_2401_13066.condUpperBound_not_decrementable_at_zero_denom`; naive ratio
  counterexample in `Papers.arxiv_2401_13066.condUpperBound_ratio_not_tendsto_at_zero_denom`).
  Whenever the denominator `1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i)` is strictly
  positive, the upper bound is approachable from above by a computable nonincreasing `[0, 1]`-valued
  rational sequence (`Papers.arxiv_2401_13066.condUpperBound_decrementable`). No subsequent
  results in the paper depend on Theorem 3(b).
- **Indexing and division conventions**: In Theorem 11 (`main.tex:1499-1514`, display
  `main.tex:1511-1514`), `condProbIntervalCount` and `confirmedCondProbCount` sum over
  `i ∈ Finset.range n` (prefix indices `0, ..., n - 1`), while
  `weaklyOptimal_condProb_frequency_bounds_from_one` establishes the same `[r, s]` `liminf` and
  `limsup` bounds when the numerator sums `i ∈ Finset.Icc 1 n` over `Computability.prefixWord z i`
  (`p(z(i+1)) / p(z(i))`) and the denominator sums `i ∈ Finset.range (n + 1)` (`0, ..., n`),
  matching the literal display at `main.tex:1511-1514`. All real ratios use Lean's totalized
  division `x / 0 = 0`, matching the paper's `0 / 0 = 0` convention (`main.tex:521`, `560-561`,
  `1531`).
