# Approximating Klee's Measure Problem and a Lower Bound for Union Volume Estimation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Karl Bringmann, Kasper Green Larsen, André Nusser, Eva
Rotenberg, and Yanheng Wang, *"Approximating Klee's Measure Problem and a Lower Bound for Union
Volume Estimation"* (`arXiv:2410.00996v2`).

## Source & Attribution

- **Title**: *Approximating Klee's Measure Problem and a Lower Bound for Union Volume Estimation*
- **Author(s)**: Karl Bringmann, Kasper Green Larsen, André Nusser, Eva Rotenberg, Yanheng Wang
- **Copyright**: Copyright © 2025 Karl Bringmann, Kasper Green Larsen, André Nusser, Eva Rotenberg, Yanheng Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.00996 (`arXiv:2410.00996v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2410_00996` and are re-exported by
`Papers/arxiv_2410_00996.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Axis-aligned boxes `Box d`, `IsEpsApprox`, Poisson `p`-samples (`IsPSample`), box shape types `HasBoxType` / `BoxClassPartition`, `AreSimilarTypes` / `AreDissimilarTypes`, `Query-Gap-Hamming` trees (`GapHammingTree`, `SolvesQueryGapHamming`), union query algorithms (`RandomizedUnionQueryAlg`), unit-cube blow-up `unitCubeBlowUp`, `IsAxisAlignedPolygon2D`, `AreEquiponderous`. |
| `SortedTree.lean` | Balanced static binary search tree over sorted arrays (`SortedTree`) with verified `O(n log n)` build and `O(log n)` predecessor/successor search step counts. |
| `SegmentTree.lean` | Multi-level `d`-dimensional segment trees (`MultiLevelSegTree`), `AppearsDS` (Lemma 1, `lem_appears`), and `InClassDS` (Lemma 3, `lem_in_class`). |
| `CrudeApprox.lean` | Karp–Luby-style crude `2`-approximation (Algorithm 1, `algCrude`, and Lemma 2, `lem_crude`). |
| `ClassOverlap.lean` | Shape-class similarity bound (Observation 1, `obs_similar`, `obs_similar_le_nine_pow`, `not_obs_similar_literal`), dissimilar-pair overlap bound (Observation 2, `obs_dissimilar`), and total class union volume bound (Lemma 5, `lem_quotient`). |
| `GridSample.lean` | Dyadic-grid rejection `p`-sampler for a single shape class (`classSampleMeasure`, `classPSample`, `lem_p_sample`, Lemma 4). |
| `KleeStep4.lean` | Class-ordered box permutation, Step 4–5 of Algorithm 2 (`kmpStep4Estimate`, `kmpStep4Steps`), quality analysis (Lemma 6, `lem_kmp_quality`), and expected time analysis (Lemma 7, `lem_kmp_time`). |
| `KleeUpperBound.lean` | Budget-truncated Algorithm 2, `1001`-repetition median boosting, **Theorem 2** (`thm_kmp`), and concrete non-vacuity witness (`thm_kmp_nonvacuity`). |
| `GapHamming.lean` | Synchronous communication simulation (`GapHammingTree.toProtocol`), `Query-Gap-Hamming` expected-access lower bound (Lemma 8, `lem_gap_hamming`), and Merlin–Arthur secret-permutation hitting-game bound (Lemma 9, `lem_mini_game`). |
| `DiscreteOracle.lean` | Discrete `2n`-object family `discreteFamily` in `ℤ^2`, exact union cardinality (`card_union_discreteFamily`), Algorithm 3 oracle (`oracleContains`, `oracleContains_iff`, `oracleSamplePt`, `oracleExecState`), counterexample `not_oracleContains_literal`, and distributional equivalence (`sum_oracleExecState_eq_sum_discrete`). |
| `OracleTree.lean` | Conversion of Algorithm 3 executions into adaptive `GapHammingTree ℓ` trees (`oracleToGapHammingTree`, `oracleToGapHammingTreeAux_spec`) and transcript measurability. |
| `DiscreteLowerBound.lean` | Per-block reduction of Algorithm 3 coordinate accesses to Lemma 9 (`lem_mini_game`) and discrete `Ω(n / ε²)` union volume query lower bound (`lem_discrete_lowerbound`). |
| `ContinuousBlowUp.lean` | Section 6 unit-cube blow-up properties (`volume_unitCubeBlowUp`, `map_uniform_unitCubeBlowUp`, `unitCubeBlowUp_discreteBox_eq_box`), 2D polygon blow-up (`blowUp2D`, `mem_blowUp2D_iff_four`), continuous query semantics (`SolvesContinuousUnionVolume`), and concrete `57`-query `N = 2` solver witness (`exists_solvesContinuousUnionVolume_two`). |
| `UnionVolumeLowerBound.lean` | `4q`-query discrete simulation of continuous algorithms (`simContByDisc`), exact coupling, **Theorem 1** (`thm_lowerbound`), and joint-hypothesis non-vacuity witness (`thm_lowerbound_nonvacuity`). |

## Coverage Map (`main-arxiv.tex`)

| Source item (`main-arxiv.tex`) | Lean declaration (`Papers.arxiv_2410_00996.*`) |
| :--- | :--- |
| Theorem 1 (`thm:lowerbound`, L145–150) | `thm_lowerbound`, `thm_lowerbound_nonvacuity` |
| Theorem 2 (`thm:kmp`, L156–159) | `thm_kmp`, `thm_kmp_nonvacuity` |
| Definition (`p`-sample, L401–404) | `IsPSample` (backed by `TauCeti.Probability.IsPoissonRandomMeasure`) |
| Lemma 1 (`lem:appears`, L414–423) | `AppearsDS`, `buildAppearsDS`, `lem_appears` |
| Lemma 2 & Algorithm 1 (`lem:crude`, `alg:crude`, L428–479) | `algCrude`, `crudeMeasure`, `lem_crude` |
| Definition (box type `(L₁, …, L_d)`, L485–488) | `HasBoxType`, `BoxClassPartition` |
| Lemma 3 (`lem:in_class`, L493–502) | `InClassDS`, `buildInClassDS`, `lem_in_class` |
| Lemma 4 (`lem:p-sample`, L506–533) | `classSampleMeasure`, `classPSample`, `lem_p_sample` |
| Lemma 5 (`lem:quotient`, L538–541, 575–595) | `lem_quotient` |
| Definition (similar/dissimilar classes, L546–548) | `AreSimilarTypes`, `AreDissimilarTypes` |
| Observation 1 (`obs:similar`, L550–557) | `obs_similar`, `obs_similar_le_nine_pow`, `not_obs_similar_literal` |
| Observation 2 (`obs:dissimilar`, L559–573) | `obs_dissimilar` |
| Algorithm 2 (`alg:kmp`, L605–619) | `kmpStep4Estimate`, `kmpStep4Steps`, `kmpTruncatedRun`, `kmpBoostedRun` |
| Lemma 6 (`lem:kmp-quality`, L621–635) | `lem_kmp_quality` |
| Lemma 7 (`lem:kmp-time`, L637–658) | `lem_kmp_time` |
| Lemma 8 (`lem:gap-hamming`, L685–694) | `GapHammingTree.toProtocol`, `lem_gap_hamming` |
| Algorithm 3 (`alg:oracle`, L717–725) | `oracleContains`, `oracleContains_iff`, `oracleSamplePt`, `oracleExecState`, `not_oracleContains_literal` |
| Lemma 9 (`lem:mini-game`, L733–764) | `MerlinRequest`, `ArthurStrategy`, `merlinEverYes`, `lem_mini_game` |
| Section 6 blow-up properties (L780–789) | `volume_unitCubeBlowUp`, `map_uniform_unitCubeBlowUp`, `unitCubeBlowUp_discreteBox_eq_box` |

## Upstream Reuse

The formalization builds directly on canonical upstream libraries:
- **`Mathlib`**: Lebesgue volume on `ℝ^d`, product measures (`Measure.pi`, `Measure.infinitePi`),
  Bochner integration, Fubini/Tonelli, Markov/Chebyshev concentration, and finite combinatorics.
- **`TauCeti`**: `TauCeti.Probability.IsPoissonRandomMeasure`, `finitePoissonLaw`,
  `poissonMeasure`, `uniformMeasure`, and product-measure moment identities.
- **`Cslib` & `CslibFrontier`**: `Cslib.Communication.Protocol`, `Cslib.Probability.PMF`,
  `CslibFrontier.Probability.Minimax.LeCam`, and `CslibFrontier.Probability.Divergence.Pi`
  (used in the unconditional proof of Lemma 8 via Le Cam's method / KL divergence on `i.i.d.`
  Bernoulli product distributions).

## Formalization Notes

During formalization of `arXiv:2410.00996v2`, two minor typographical inaccuracies in the source
preprint were verified by compiling counterexamples under standard Lean axioms, and repaired
without affecting either main theorem:

1. **Observation 1 (`obs:similar`, `main-arxiv.tex:550–557`, `arXiv:2410.00996v2`)**:
   Two types `L, L' ∈ ℤ^d` are defined as similar when `2^{|L_k - L'_k|} < n^4` for all `k`
   (`|L_k - L'_k| < 4 log₂ n`). In each coordinate there are `2 ⌊4 log₂ n⌋ + 1` integer offsets
   (including the zero offset `L'_k = L_k`), giving up to `(8 log₂ n + 1)^d` similar classes rather
   than the literal printed `8^d log^d(n)`. In `ClassOverlap.lean`,
   `Papers.arxiv_2410_00996.not_obs_similar_literal` exhibits a concrete family of `n = 32769`
   proper boxes in `ℝ^2` with `14640` distinct similar classes, strictly exceeding
   `8^2 (log₂ 32769)^2` (and `8^2 (ln 32769)^2`). We prove the sharp bound `(8 log₂ n + 1)^d`
   (`obs_similar`) and `(9 log₂ n)^d` for `n ≥ 2` (`obs_similar_le_nine_pow`), and verify that the
   downstream Lemma 5 (`lem_quotient`, `∑_t Vol(U_t) ≤ 2^{3d+1} log₂^d(n) · V`) holds verbatim as
   stated via a slightly sharper grouping argument that absorbs the `+ 1` offset term.

2. **Algorithm 3 `Contains` formula (`alg:oracle`, `main-arxiv.tex:723`, `arXiv:2410.00996v2`)**:
   The printed `Contains((a, b), X_i)` step writes `j := ⌊a / n⌋`, `s := a - j n`, and tests
   `x_i = b`. Because the non-base points of `X_i` are placed at `(j n + π_j(i), x_j)` for
   `j ∈ {1, …, ℓ}` and `π_j(i) ∈ {1, …, n}` (`a ∈ {n + 1, …, n ℓ + n}`), both the divisibility
   boundary `π_j(i) = n` (where `a = (j + 1) n` gives `⌊a / n⌋ = j + 1` and `s = 0 ∉ {1, …, n}`)
   and the vector index `x_i` (rather than `x_j`) disagree with membership in `X_i`. In
   `DiscreteOracle.lean`, `Papers.arxiv_2410_00996.not_oracleContains_literal` refutes the literal
   formula at `n = 2, ℓ = 2` (showing `oracleContainsLiteral` returns `false` on a point belonging
   to `X_0`), and `decodeBlockShift` / `oracleContains` / `oracleContains_iff` formalize the exact
   1-indexed decoding (`j = ⌊(a - (n + 1)) / n⌋`, `s = (a - (n + 1)) mod n`, testing `π_j(i) = s`
   and `x_j = b`) required by the Section 5 reduction and Theorem 1.
