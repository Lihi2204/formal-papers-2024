# SPIDER: Improved Succinct Rank and Select Performance (`arXiv:2405.05214`)

## Source & Attribution

- **Title**: *SPIDER: Improved Succinct Rank and Select Performance*
- **Author(s)**: Matthew D. Laws, Jocelyn Bliven, Kit Conklin, Elyes Laalai, Samuel McCauley, Zach S. Sturdevant
- **Copyright**: \Copyright{Matthew D. Laws, Jocelyn Bliven, Kit Conklin, Elyes Laalai, Samuel McCauley, Zach S. Sturdevant}
- **Source**: https://arxiv.org/abs/2405.05214 (`arXiv:2405.05214`); DOI: https://doi.org/10.4230/LIPIcs.SEA.2024.22
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical definitions, data structures, query algorithms, correctness theorems, space-overhead bounds, and analytical cache-miss comparison model from Laws et al., *SPIDER: Improved Succinct Rank and Select Performance* (`arXiv:2405.05214`, SEA 2024).

- **Formalized in full (Sections 1.1 and 2.1–2.4)**:
  - Canonical `Rank` and `Select` specifications on `Cslib.BitString`, Galois equivalences, bidirectional linear scan correctness (`blockScan`), and power-of-two sampling thresholds (`samplingThreshold`).
  - 64-bit word `popcount`, 8-word 512-bit cache-line rank and fast select, and the Section 1.1 strawman (`≤ 13.3%` overhead) and two-level rank baselines.
  - **SPIDER Rank (Section 2.1)**: 512-bit interleaved basic blocks (16-bit local rank + 496-bit original-block payload), 63488-bit superblocks, lossless bit recovery, end-to-end rank correctness, and exact `33 / 992 < 3.33%` space overhead.
  - **SPIDER Select (Section 2.2)**: two-level select arrays (`σ_h`, `σ_ℓ` with the `0.99` density factor and footnote 3 threshold behavior), superblock search, well-specified bounds, uniform interpolation exactness, `b < a` boundary adjustment, unconditional global range guarantee `0 ≤ p' ≤ n - 1`, adjacent-superblock exactness, end-to-end select correctness, and `3.83%` total space overhead.
  - **Non-Interleaved SPIDER (Section 2.3)**: untouched bit vector `V`, 65536-bit superblocks, 16-bit second-level local ranks, single-level select array (`σ`), unconditional prediction range, end-to-end rank and select correctness, and `3.62%` space overhead.
  - **Analytical Cache-Miss Comparison (Section 2.4)**: rank cache-miss dominance (`≤ 2` vs. `≤ 3`) and the select cache-miss tradeoff `1 + g` vs. `2 + g / 16` with exact break-even `g = 16 / 15` (`g ≤ 1` for integer block error).
  - **Witnesses & Source Notes**: non-degenerate multi-superblock intended-domain witnesses (`126976`-bit SPIDER, `131072`-bit NI-SPIDER, `1024`/`2048`-bit baselines) and compiling counterexample theorems for the source notes below.
- **Outside theorem-proving scope**: Section 2.5 (Table 1 empirical prediction accuracy on synthetic/protein datasets) and Section 3 (C implementation timing benchmarks on x86-64 hardware) report empirical measurements rather than mathematical theorems and are not formalized.

## Module Structure

| Module | File | Contents |
|---|---|---|
| `Papers.arxiv_2405_05214` | `Papers/arxiv_2405_05214.lean` | Public umbrella re-exporting all submodules |
| `Papers.arxiv_2405_05214.RankSelect` | `Papers/arxiv_2405_05214/RankSelect.lean` | `rankBefore`, `rank`, `select`, Galois equivalences, `blockScan`, `samplingThreshold` |
| `Papers.arxiv_2405_05214.CacheLine` | `Papers/arxiv_2405_05214/CacheLine.lean` | 64-bit word popcount, 512-bit cache-line rank/fast select, §1.1 baselines |
| `Papers.arxiv_2405_05214.SpiderRank` | `Papers/arxiv_2405_05214/SpiderRank.lean` | §2.1 interleaved SPIDER rank index, lossless recovery, rank correctness, `3.33%` bound |
| `Papers.arxiv_2405_05214.SpiderSelect` | `Papers/arxiv_2405_05214/SpiderSelect.lean` | §2.2 two-level SPIDER select, `b < a` adjustment, range & correctness, `3.83%` bound |
| `Papers.arxiv_2405_05214.NonInterleavedSpider` | `Papers/arxiv_2405_05214/NonInterleavedSpider.lean` | §2.3 `ni-spider` rank/select & `3.62%` bound; §2.4 cache-miss comparison model |
| `Papers.arxiv_2405_05214.Witnesses` | `Papers/arxiv_2405_05214/Witnesses.lean` | Multi-superblock joint witnesses and compiling counterexamples for source notes |

## Upstream Declarations Reused

The formalization builds directly on canonical bit-string and rank/select primitives from `Cslib` and `CslibFrontier` (in addition to `Mathlib`):

- `Cslib.BitString` (`Cslib.Foundations.Data.BitString`)
- `Cslib.BitString.weight` (`CslibFrontier.Foundations.Data.BitString.Weight`)
- `Cslib.BitString.positions` (`CslibFrontier.Foundations.Data.BitString.Positions`)
- `Cslib.BitString.block` (`CslibFrontier.Foundations.Data.BitString.Block`)
- `Cslib.BitString.equivFin`, `Cslib.BitString.fstBits`, `Cslib.BitString.sndBits` (`CslibFrontier.Foundations.Data.BitString.Basic`, `CslibFrontier.Foundations.Data.BitString.Binary`)
- `Cslib.DataStructure.Dictionary.KickTree.FourRussians.{popcount, rank1, select1}` (`CslibFrontier.DataStructure.Dictionary.KickTree.Metadata`)
- `finProdFinEquiv_val_div`, `finProdFinEquiv_val_mod` (`CslibFrontier.Foundations.Data.Fin.Prod`)

## Source-to-Lean Correspondence

| Paper Location (`main.tex`) | Claim / Construction | Lean Declaration (`Papers.arxiv_2405_05214.*`) |
|---|---|---|
| §1 (`L113-118`) | `Rank(i)`, `Select(j)`, `Rank(Select(j)) = j`, minimality | `rank`, `select`, `rank_select`, `select_le_of_rank_eq` |
| §1.1 (`L154-174`) | Strawman rank/select index & `≤ 13.3%` overhead (`σ = 8192`) | `StrawmanIndex`, `strawmanRankQuery_eq_rank`, `strawmanSelectQuery_eq_select`, `strawmanOverhead_le` |
| §1.1 (`L182-190`) | Two-level rank index (`2 ^ b` superblocks, `b`-bit local ranks) | `TwoLevelRankIndex`, `twoLevelLowRank_lt_two_pow`, `twoLevelRankQuery_eq_rank`, `twoLevelSpaceBits_eq` |
| §1.1 (`L196-205`) | 8-word 64-bit cache-line `popcount` rank & fast select | `wordPopcount_eq_weight`, `cacheLineRank_eq_rank`, `cacheLineFastSelect_eq_some_select` |
| §2.1 (`L337-352`) | 512-bit interleaved basic block (`16 + 496`), lossless recovery | `SpiderBasicBlock`, `SpiderRankIndex`, `spiderLocalRank_lt_two_pow_sixteen`, `spiderRecoverBit_eq` |
| §2.1 (`L360-374`) | SPIDER rank query correctness & `(i / 496) >>> 7 = i / 63488` | `spiderRankArray_add_localRank_eq_rankBefore`, `div_origBlock_shiftRight_seven`, `spiderRankQuery_eq_rank` |
| §2.2 (`L388-418`) | `σ_h`, `σ_ℓ`, fn. 3 (`0.5 < d ≤ 0.505`), array lengths & 16-bit offsets | `spiderSigmaH_eq_real_formula`, `spiderSigmaL_eq_real_formula`, `spiderSigmaL_density_threshold_fn3`, `spiderHighSelectArray_length_le`, `spiderLowSelectArray_length_le`, `spiderLowSelectArray_lt_superblock` |
| §2.2 (`L427-431`) | High-level superblock search correctness | `spiderFindSuperblock_eq` |
| §2.2 (`L473-491`) | Well-specified bounds & uniform interpolation (Equation 1) | `IsWellSpecified`, `spiderWellSpecified_bounds`, `spiderPrediction_exact_of_uniform` |
| §2.2 (`L502-510`) | `b < a` boundary adjustment, `0 ≤ p' ≤ n - 1`, adjacent superblocks | `spiderAdjustedPrediction`, `spiderAdjustedPrediction_mem_range`, `spiderAdjustedPrediction_adjacent_superblocks` |
| §2.2 (`L494-515`) | Basic-block scan & end-to-end SPIDER `Select(i)` correctness | `spiderInitBasicBlock_lt`, `spiderFindBasicBlock_eq`, `spiderSelectQuery_eq_select` |
| §2.2 (`L517-520`) | Space bounds: `3.33%` rank, `0.495%` select, `3.83%` total | `spiderRankOverhead_eq`, `spiderSelectExtraBits_le`, `spiderTotalExtraBits_le` |
| §2.3 (`L541-555`) | Non-Interleaved SPIDER (`ni-spider`) 16-bit local ranks & rank query | `NonInterleavedSpiderIndex`, `niLocalRank_lt_two_pow_sixteen`, `niRankQuery_eq_rank` |
| §2.3 (`L558-574`) | `ni-spider` threshold `σ`, range, select correctness & `3.62%` space | `niSigma_eq_real_formula`, `niPrediction_mem_interval`, `niSelectQuery_eq_select`, `niExtraBits_le` |
| §2.4 (`L581-588`) | Cache-miss comparison: rank (`≤ 2 < ≤ 3`) & select break-even | `spiderRankCacheMisses_lt_niRankCacheMisses`, `niSecondLevelEntriesPerCacheLine_eq`, `selectCacheMisses_eq_iff`, `spiderSelectCacheMisses_lt_of_nat_iff` |

## Formalization Notes

During formalization of the compiled source (`main.tex`, `arXiv:2405.05214`), several minor typographical or edge-case discrepancies in the prose formulas were identified. In each case we commit a compiling counterexample theorem in `Papers.arxiv_2405_05214.Witnesses` (proved under standard Lean axioms) alongside the corrected statement used by the full end-to-end proofs:

1. **Superblock/basic-block shift direction (`main.tex:374`, `arXiv:2405.05214`)**: The prose states that after computing `⌊i / 63488⌋`, right-shifting by `7` gives `⌊i / 496⌋`. Because `63488 = 128 * 496 = 2^7 * 496`, the direction is reversed (`(496 / 63488) >>> 7 = 0 ≠ 1 = 496 / 496`, witnessed by `Papers.arxiv_2405_05214.counterexample_superblock_shift_direction`). The valid identity `(i / 496) >>> 7 = i / 63488` is proved in `Papers.arxiv_2405_05214.div_origBlock_shiftRight_seven`.
2. **Basic-block word count (`main.tex:367`, `arXiv:2405.05214`)**: The prose writes that `popcount` runs on the first `⌊i / 64⌋ + 1` words of the `8`-word basic block using global index `i`. For `i ≥ 512` this exceeds `8`, and even within block `0` at `i = 48` the 16-bit header places bit `48` at cache-line slot `16 + 48 = 64` (word `1`, requiring `2` words, witnessed by `Papers.arxiv_2405_05214.counterexample_word_count_formula`). The formalization uses `(16 + i % 496) / 64 + 1 ≤ 8` (`Papers.arxiv_2405_05214.spiderWordIndex_lt_eight` and `spiderRankQuery_eq_rank`).
3. **Superblock scan inequality (`main.tex:430`, `arXiv:2405.05214`)**: The prose describes decrementing `s` when `i` is strictly less than `rankArray[s]`. Since `rankArray[s]` stores the exclusive count `rankBefore V (63488 * s)`, the boundary condition `i = rankArray[s]` belongs to an earlier superblock (`rankArray[s] < i ≤ rankArray[s + 1]`). Witnessed on a 2-superblock vector in `Papers.arxiv_2405_05214.counterexample_superblock_strict_lt_scan`; the non-strict downward loop (`i ≤ R[s]`) is proved in `Papers.arxiv_2405_05214.spiderFindSuperblock_eq`.
4. **SPIDER basic-block downward scan comparison (`main.tex:497`, `arXiv:2405.05214`)**: The prose states *"While this sum is at most `i`, we decrement `B`"*, which reverses the direction and decrements past the true block whenever `before(B) < i` (witnessed by `Papers.arxiv_2405_05214.counterexample_spider_basicBlock_reversed_scan`). The formalization decrements while `i ≤ before(B)` and increments while `before(B + 1) < i` (`Papers.arxiv_2405_05214.spiderFindBasicBlock_eq`).
5. **Non-Interleaved SPIDER rank prose indices (`main.tex:552-553`, `arXiv:2405.05214`)**: While the data structure definition at `main.tex:541-549` accurately specifies `rankArray[s] = Rank(65536 s - 1)` and `secondLevelRank[B] = Rank(512 B - 1) - Rank(65536 ⌊512 B / 65536⌋ - 1)`, the query prose at `main.tex:552-553` omits the `65536` factor and writes `r₂ = Rank(⌊i / 512⌋ - 1)` (witnessed by `Papers.arxiv_2405_05214.counterexample_ni_rank_prose_formula`). `Papers.arxiv_2405_05214.niRankQuery_eq_rank` formalizes the intended sum `rankArray[⌊i / 65536⌋] + secondLevelRank[⌊i / 512⌋] + popcount`.
6. **Non-Interleaved SPIDER upward scan superblock index (`main.tex:571`, `arXiv:2405.05214`)**: The prose writes the `(⌊B / 128⌋ - 1)`-st rank array entry plus the `(B + 1)`-st second-level rank entry, which is negative for `B < 128` and reads the wrong superblock at `B = 127` (witnessed by `Papers.arxiv_2405_05214.counterexample_ni_basicBlock_superblock_index`). Using superblock index `⌊(B + 1) / 128⌋` gives the exact count before block `B + 1` (`Papers.arxiv_2405_05214.niFindBasicBlock_eq`).
7. **Entry `0` of `lowSelectArray` and the `0 ≤ p' ≤ n - 1` range guarantee (`main.tex:414, 502-510`, `arXiv:2405.05214`)**:
   - Storing `lowSelectArray[0] = 0` (`Select(0) := 0`) is necessary for `0 ≤ p' ≤ n - 1` (`main.tex:510`): if entry `0` instead stored `Select(1) % 63488 > b`, then at `s = 0, ℓ = 0` the test `R[0] = 0 ≥ 0 = σ_ℓ * 0` triggers `a' = a - 63488` and yields `p' < 0` (witnessed by `Papers.arxiv_2405_05214.counterexample_lowSelect0_nonzero_negative_pred`). With `lowSelectArray[0] = 0`, `Papers.arxiv_2405_05214.spiderAdjustedPrediction_mem_range` holds unconditionally for all `1 ≤ i ≤ n₁`.
   - Note also that in exact rational arithmetic `ℚ`, the unadjusted Equation (1) prediction `spiderRawPrediction` already lies inside `[63488 * s, 63488 * (s + 1) - 1] ⊆ [0, n - 1]` even when `b < a` (`Papers.arxiv_2405_05214.spiderRawPrediction_mem_superblock`), because `0 < (i - σ_ℓ * ℓ) / σ_ℓ ≤ 1`; the out-of-range behavior described at `main.tex:502-503` reflects unsigned integer underflow of `b - a` in C implementations.
8. **Sparse-vector clamping for sampling thresholds (`main.tex:392, 410, 561`, `arXiv:2405.05214`)**: When a bit vector is very sparse (e.g., `63488 * n₁ < n`), the unclamped real ceiling `2 ^ ⌈log₂(63488 * n₁ / n)⌉` is `< 1` rather than a positive integer stride (witnessed by `Papers.arxiv_2405_05214.counterexample_sparse_sigmaH_real_lt_one`). Clamping the exponent to `ℕ` (`Nat.ceil`, implemented via `samplingThreshold`) yields `σ ≥ 1` while matching `2 ^ ⌈log₂(·)⌉₊` identically (`spiderSigmaH_eq_real_formula`, `spiderSigmaL_eq_real_formula`, `niSigma_eq_real_formula`).
