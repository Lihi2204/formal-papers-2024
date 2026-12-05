# BAT-LZ Out of Hell (`arXiv:2403.09893`)

Lean 4 formalization of *BAT-LZ Out of Hell* by Zsuzsanna Lipták, Francesco Masillo, and Gonzalo Navarro (`arXiv:2403.09893`), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero megatheorem axioms.

## Source & Attribution

- **Title**: *BAT-LZ Out of Hell*
- **Author(s)**: Zsuzsanna Lipták, Francesco Masillo, Gonzalo Navarro
- **Copyright**: Zsuzsanna Lipták, Francesco Masillo, Gonzalo Navarro
- **Source**: https://arxiv.org/abs/2403.09893 (`arXiv:2403.09893v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

Every mathematical definition, observation, algorithmic complexity theorem, data structure invariant, and worked example in the compiled text of `main.tex` (`arXiv:2403.09893v1`) is formalized inside `namespace Papers.arxiv_2403_09893` and exported via `Papers/arxiv_2403_09893.lean`. Empirical C-implementation benchmarks on the Pizza&Chili corpus in Section 8 are outside the scope of mathematical proof, while the Section 8 BAT-LZ1 baseline algorithm and phrase-count identity are formalized in full.

Upstream `Cslib` and `CslibFrontier` declarations reused directly:

- **Lempel-Ziv (`Cslib.Algorithms.Lean.LempelZiv.LZ77`):** `IsHistory`, `complexity` (bridged to leftward parses via `isHistory_parseSubstrings_of_nonOverlapping` and `lz77_complexity_le_of_nonOverlapping`).
- **Suffix arrays (`Cslib.Algorithms.Lean.SuffixArray`):** `IsSuffixArray`, `rankArray`, `search`, `search_spec` (used directly in Observation 1, suffix-array construction, SA-interval refinement, and Theorem 1).
- **Standard Word RAM (`Cslib.WordRAM`, `Cslib.WordRAM.Realization`, `Cslib.DataStructure.Memory`):** `Program .standard`, `Data`, `State.init`, `Runs`, `step`, `Fits`, `InputFits`, `ExecutesList`, `outputList`, `IsRandFree`, `ReadsWidth`, `Realizes`, `stripRand`, `Memory.Prog`, `Memory.State`, `Memory.spec`, `Memory.ValidHistory`, `Memory.mem_clientState_of_frontier_le`, `Memory.frontier_le_clientState`.

## 1:1 Map from Source Statements to Lean Declarations

All declarations below live in `namespace Papers.arxiv_2403_09893`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| §3 Definition 1: Leftward parse & LZ parse (`main.tex:259–266`) | `Phrase`, `IsLeftwardPhraseAt`, `IsLeftwardParse`, `IsLZParse`, `flatten_parseSubstrings`, `length_lzParse_le`, `lz77_complexity_le_of_nonOverlapping` | `Defs.lean` |
| §3 Overlap periodicity (`main.tex:343–346`) | `overlap_periodicity` | `Defs.lean` |
| §3 Definition 2: Chain length `C[j]` (`main.tex:348–351`) | `extendChain`, `chainLengths`, `getElem_chainLengths_explicit`, `getElem_chainLengths_nonoverlap`, `getElem_chainLengths_overlap_head`, `getElem_chainLengths_overlap_tail` | `Defs.lean` |
| §3 Random access bounded by chain length (`main.tex:309–315`) | `locatePhrase`, `extractChar`, `extractChar_eq_some`, `extractChar_steps_le_of_isBATLZParse` | `Defs.lean` |
| §3 Worked examples on `alabaralalabarda$` (`main.tex:295–335`) | `exAlabarText`, `exAlabarLZ`, `exAlabarBATLZ1`, `example_alabaralalabarda_lz`, `example_alabaralalabarda_batlz_c1` | `Examples.lean` |
| §4 Definition 3: BAT-LZ & Greedy BAT-LZ parse (`main.tex:375–380`) | `IsBATLZParse`, `IsValidPrefix`, `isValidPrefix_iff_exists_phrase`, `IsGreedyBATLZParse`, `isLZParse_iff_isGreedyBATLZParse_length` | `Defs.lean` |
| §4 `D`-array definition & update invariant (`main.tex:401–404, 427–436`) | `distToC`, `distToCBounded`, `DArrayInv`, `dArrayInv_init`, `updateDStep`, `updateDStep_preserves_inv` | `Observation.lean` |
| §4 Observation 1 & 3D range emptiness (`main.tex:414–423, 445–450`) | `observation_valid_prefix_iff`, `observation_grid_3d_iff` | `Observation.lean` |
| §4 **Theorem 1** (`main.tex:473–476`): `O(n)`-space / `O(n log³ n)`-time and `O(n log n)`-space / `O(n log² n)`-time Greedy BAT-LZ on Word RAM | `greedy_batlz_linear_space`, `greedy_batlz_fast_time`, `greedy_batlz_theorem`, `greedy_batlz_theorem_witness` | `WordRAM/GreedyBATLZ.lean` |
| §5 Wavelet matrix & 1-bit heap / segment-tree dynamic 5-sided geometric structures (`main.tex:482–555`) | `wmRangeDecomp_spec`, `navigateHeap_spec`, `updateHeapBits_valid`, `query5Sided_spec`, `buildGeom1Prog_spec`, `update1Prog_spec`, `query5Sided1Prog_spec`, `buildGeom2Prog_spec`, `update2Prog_spec`, `query5Sided2Prog_spec` | `WaveletMatrix.lean`, `HeapRMQ.lean`, `WordRAM/Geom*.lean` |
| §6 Non-optimality of Greedy BAT-LZ (`main.tex:565–588`) | `exAlabarGreedyC2Bad`, `example_greedy_batlz_nonoptimal` | `Examples.lean` |
| §6 Minmax suffix-tree parser, `E`-array stopping, and `O(z' n² log n) ⊆ O(n³ log n)` time (`main.tex:593–624`) | `stNodes`, `stParent_spec`, `stE`, `stE_mono`, `stE_stop_sound`, `STAnnot`, `minmaxAnnotExact_spec`, `minmaxMatch_valid`, `minmaxExactParse_isBATLZParse`, `minmax_time_bound` | `SuffixTree.lean` |
| §6 Example 1 (`main.tex:626–628`) | `example_greedier_alabaralalabarda` | `SuffixTree.lean` |
| §7 Greedier parser optimality (`main.tex:631–636`) | `bestDWitness`, `greedierMatch_spec`, `greedierParse_isGreedyBATLZParse`, `greedier_real_guard_witness` | `SuffixTree.lean` |
| §8 BAT-LZ1 postprocessing baseline (`main.tex:651–654`) | `batlz1Cut`, `length_batlz1Cut`, `batlz1Cut_isBATLZParse`, `batlz1_zero_chain_witness` | `Examples.lean` |

## Module Structure

- `Papers/arxiv_2403_09893.lean` — Umbrella module re-exporting all 21 submodules.
- `Papers/arxiv_2403_09893/Defs.lean` — Leftward/LZ/BAT-LZ/Greedy BAT-LZ parses, chain lengths, overlap periodicity, extraction, and LZ optimality.
- `Papers/arxiv_2403_09893/Observation.lean` — `D`-array semantics, Observation 1, 3D range-emptiness equivalence, and amortized `D`-update invariant.
- `Papers/arxiv_2403_09893/Examples.lean` — Worked examples on `"alabaralalabarda$"` (§§3, 6) and BAT-LZ1 baseline (§8).
- `Papers/arxiv_2403_09893/WaveletMatrix.lean` — Pure wavelet matrix specification and range decomposition (`O(log n)` ranges).
- `Papers/arxiv_2403_09893/HeapRMQ.lean` — Pure 1-bit-per-node heap RMQ, segment-tree max, and 5-sided query correctness.
- `Papers/arxiv_2403_09893/SuffixTree.lean` — Enhanced suffix tree, Minmax parser, Example 1, `O(z' n² log n)` bound, and Greedier parser.
- `Papers/arxiv_2403_09893/WordRAM/MergeSort.lean`, `SuffixArray.lean`, `SARefine.lean` — Deterministic Word-RAM pair merge sort, prefix-doubling suffix array + inverse suffix array construction (`O(n log² n)`), and `O(log n)` SA binary-search refinement.
- `Papers/arxiv_2403_09893/WordRAM/WaveletProg.lean`, `WaveletBuild.lean`, `WMDecomp.lean` — Bit-packed Word-RAM wavelet matrix (`O(n)` words space), `O(1)` half-table popcount rank, `O(log n)` downward tracking and 2D range decomposition.
- `Papers/arxiv_2403_09893/WordRAM/GeomLinearBuild.lean`, `GeomLinearUpdate.lean`, `GeomLinear.lean` — Linear-space (`O(n)` words) dynamic 5-sided geometric structure with `O(log³ n)` update and query.
- `Papers/arxiv_2403_09893/WordRAM/GeomFastBuild.lean`, `GeomFast.lean` — Fast-time (`O(n log n)` words) dynamic 5-sided geometric structure with `O(log² n)` update and query.
- `Papers/arxiv_2403_09893/WordRAM/GreedyBATLZParams.lean`, `GreedyBATLZCore.lean`, `GreedyBATLZRealize.lean`, `GreedyBATLZ.lean` — End-to-end polymorphic Greedy BAT-LZ Word-RAM driver, realization certificates, and Theorem 1 (`greedy_batlz_theorem`).

## Formalization Notes

All observations below concern compiled statements in `main.tex` (`arXiv:2403.09893v1`) and are paired with compiling public witnesses under standard Lean axioms:

1. **Section 7 Greedier `txtpos` updates on overlapping occurrences (`main.tex:635–636`, `arXiv:2403.09893v1`):** Section 7 updates a node `v` with `minmax(v) = c` by setting `txtpos(v) ← j` when `D[j] > D[txtpos(v)]` during the leaf-to-root traversal. In Section 6 (`main.tex:617`), optimistic updates on partially filled intervals (`j + sd(v) - 1 > i + ℓ`) are gated on `real(v) = 0`. For Greedier, however, an overlapping occurrence `s < i` with `s + sd(v) > i` can yield a strictly larger `D[s]` even after `real(v) = 1` has already been set by an earlier complete occurrence with `minmax(v) = c`. `Papers.arxiv_2403_09893.greedier_real_guard_witness` demonstrates this on `T = "abaaaac$"` (`c = 1`), where after `a | b | aa` (`C = [0, 0, 1, 0]`) node `u = "aa"` has `real(u) = true`, `minmax(u) = 1`, and `D[2] = 0`, yet the overlapping occurrence `s = 3` has `D[3] = n` and witnesses the valid length-2 prefix `"aa"` at `i = 4`. Maintaining `bestDWitness` over all started occurrences `s < i` recovers full greedy optimality (`Papers.arxiv_2403_09893.greedierParse_isGreedyBATLZParse`).
2. **Section 8 BAT-LZ1 cut-count formula (`main.tex:654`, `arXiv:2403.09893v1`):** Section 8 describes the BAT-LZ1 phrase count as adding to the LZ phrase count `z` the number of positions `i` where `C[i] mod (c + 1) = 0`. Since every explicit phrase-ending character has `C[i] = 0` (which also satisfies `0 mod (c + 1) = 0`), counting all such positions without requiring `C[i] > 0` adds `z` extra cuts for the already explicit phrase endings. `Papers.arxiv_2403_09893.batlz1_zero_chain_witness` exhibits this on `T = "alabaralalabarda$"` with `exAlabarLZ` and `c = 1` (`10` phrases via `0 < C[j] ∧ C[j] % 2 = 0` vs. `17` without `0 < C[j]`), and `Papers.arxiv_2403_09893.length_batlz1Cut` and `Papers.arxiv_2403_09893.batlz1Cut_isBATLZParse` establish the exact phrase count and BAT-LZ validity under the positive-chain-length condition `0 < C[j]`.
