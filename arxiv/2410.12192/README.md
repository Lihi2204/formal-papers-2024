# Rainbow Combinatorial Lines in Hypercubes (`arXiv:2410.12192`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Michael Zheng's preprint *"Rainbow Combinatorial Lines in Hypercubes"* (`arXiv:2410.12192v2`, submitted `2024-10-15`, updated `2024-10-16`, CC BY 4.0).

## Overview

All definitions, intermediate lemmas, propositions, theorems, and corollaries of `Anti_Hales_Jewett_Hypercubes.tex` (`arXiv:2410.12192v2`) are formalized inside `namespace Papers.arxiv_2410_12192` without `sorry` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization states every result directly on the canonical anti-Hales–Jewett carriers in [`PaperLib/Combinatorics/Ramsey/AntiHalesJewett.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Ramsey/AntiHalesJewett.lean) (`Combinatorics.Line`, `Combinatorics.Line.IsRainbow`, `Combinatorics.IsRainbowFree`, `Combinatorics.IsMinimalColoring`, `Combinatorics.antiHalesJewett`).

## Module Architecture

- [`Papers/arxiv_2410_12192/Basic.lean`](Papers/arxiv_2410_12192/Basic.lean):
  - Definitions 1.1–1.5 (`[k]^n` via `Fin n → Fin k` and `Nat.finEquivIccOne`, combinatorial lines, rainbow lines, rainbow-free colorings, `ah(k, n)`, and minimal colorings with unique dominant color).
  - Theorem 1.1 (Hales–Jewett Theorem, 1963: `halesJewett_1963`).
  - Section 1 map `f : [3]^2 → [9]` (`threeSquaredToNine`) and arithmetic-progression non-line witness (`threeSquaredToNine_ap_example`, `threeSquaredToNine_not_line`).
  - Unnumbered Section 2 observations (`hypercube_layer_partition`, `antiHalesJewett_one_dim`), Lemma 2.4 (`line_meets_all_layers`), and the layer-slicing and exclusive/shared color-set API (`layerSlice`, `layerColors`, `layerExclColors`, `eq_otherLayers_of_mem_layerExclColors`, `card_union_three_add_inters`).
- [`Papers/arxiv_2410_12192/GeneralBounds.lean`](Papers/arxiv_2410_12192/GeneralBounds.lean):
  - Theorem 2.1 (`recursive_lower_bound`, `recursive_upper_bound`, `recursive_bounds`): `(k - 2) * ah(k, n - 1) - k + 3 < ah(k, n) ≤ k * ah(k, n - 1) - k - 1` for `k > 2, n > 1`.
  - Theorem 2.2 (`nonrecursive_lower_bound`, `nonrecursive_upper_bound`, `nonrecursive_bounds`): `(k - 1)^n < ah(k, n) ≤ ((k - 1)^2 - 2) / (k - 1) * k^(n - 1) + (k + 1) / (k - 1)` for `k, n > 2`.
  - Corollary 2.3 (`three_hypercube_bounds`): `2^n < ah(3, n) ≤ 3^(n - 1) + 2` for `n ≥ 1`.
  - Corollary 2.5 (`improved_nonrecursive_upper_bound`) and `k = 2` counterexample (`erratum_corollary_2_5_counterexample_k_two`); see `## Formalization Notes`.
  - Theorem 3.1 (`two_hypercube_exact`): `ah(2, n) = 2` for `n ≥ 1`.
- [`Papers/arxiv_2410_12192/ThreeCubeValues.lean`](Papers/arxiv_2410_12192/ThreeCubeValues.lean):
  - Explicit rainbow-free 4-coloring of `[3]^2` (`rf4Coloring`, Figure 1) proving `ah(3, 2) = 5` (`three_two_exact`).
  - Explicit rainbow-free 10-colorings of `[3]^3` (`rf10Coloring1`, `rf10Coloring2`, Figure 2) proving `ah(3, 3) = 11` (`three_three_exact`).
- [`Papers/arxiv_2410_12192/ThreeCubeLayers.lean`](Papers/arxiv_2410_12192/ThreeCubeLayers.lean):
  - Lemma 4.1 (`lemma_4_1_layer_structure`): in any rainbow-free 10-coloring of `[3]^3`, every `[3]^2`-layer has 3 exclusive colors and every pair of distinct layers shares 1 color.
  - Lemma 4.2 (`lemma_4_2_minimal_coloring`): every rainbow-free 10-coloring of `[3]^3` is minimal with the shared color dominant.
- [`Papers/arxiv_2410_12192/ThreeCubeClassification.lean`](Papers/arxiv_2410_12192/ThreeCubeClassification.lean):
  - Lemma 4.3 (`lemma_4_3_two_cube_classification`): classification of minimal rainbow-free 4-colorings of `[3]^2` into `S₁` (`twoCubeClassS1`, Figure 3) and `S₂` (`twoCubeClassS2`, Figure 4).
  - Lemma 4.4 (`lemma_4_4_three_cube_layers_in_S2`): every `[3]^2`-layer of a rainbow-free 10-coloring of `[3]^3` belongs to `S₂`.
  - Lemma 4.5 (`lemma_4_5_three_cube_classification`): exact classification of rainbow-free 10-colorings of `[3]^3` into Pattern 1 (`rf10Pattern1Set`) and Pattern 2 (`rf10Pattern2Set`, Figure 7).
- [`Papers/arxiv_2410_12192/FourCubeAppendix.lean`](Papers/arxiv_2410_12192/FourCubeAppendix.lean):
  - Appendix A (`appendix_a_no_p1_p2_dominant_shared`, Figures 8–13): elimination of all 6 placements `(a ≠ b)` of Patterns 1 and 2 on two `[3]^3`-layers of `[3]^4` whose only shared color is their common dominant color.
- [`Papers/arxiv_2410_12192/FourCubeBounds.lean`](Papers/arxiv_2410_12192/FourCubeBounds.lean):
  - Lemma 4.6 (`lemma_4_6_excl_colors_le_nine`), Lemma 4.7 (`lemma_4_7_layers_share_at_most_one`), and Lemma 4.8 (`lemma_4_8_common_color`).
  - Theorem 4.9 (`theorem_4_9_bounds`): `ah(3, 4) ≤ 27` and `ah(3, n) ≤ 3^(n - 1) - 2 * 3^(n - 4) + 2` for `n > 4`.
- [`Papers/arxiv_2410_12192/FourCubeColoring.lean`](Papers/arxiv_2410_12192/FourCubeColoring.lean):
  - Explicit rainbow-free 23-coloring of `[3]^4` (`rf23Coloring`, Figure 14) and Corollary 4.10 (`corollary_4_10_four_cube_range`): `24 ≤ ah(3, 4) ≤ 27`.
- [`Papers/arxiv_2410_12192.lean`](Papers/arxiv_2410_12192/Umbrella.lean):
  - Public entry point re-exporting all modules and verifying concrete specializations.

## Formalization Notes

### 1. Missing `k > 2` Hypothesis in Corollary 2.5

- **Source location**: `Anti_Hales_Jewett_Hypercubes.tex`, lines 111–113 (`arXiv:2410.12192v2`, submitted `2024-10-15`, updated `2024-10-16`):
  > **Corollary 2.5.** *Suppose we know $ah(k, m) \leq a_m$. Then for $n > m$, $ah(k, n) \leq \frac{(a_m - 1)(k - 1) - 2}{k - 1}\cdot k^{n-m} + \frac{k + 1}{k - 1}$.*
- **Note**: In Section 2, Theorems 2.1 and 2.2 explicitly assume $k > 2$ in their statements (lines 57–62), whereas the unnumbered observation $ah(k, 1) = k$ (line 74) holds for all $k \ge 1$ and is used at $k = 2$ in Section 3 (line 121). Corollary 2.5 is derived by iterating the Theorem 2.1 recursive upper bound starting from $ah(k, m) \leq a_m$, but its statement omits repeating the $k > 2$ hypothesis. At $k = 2$, $m = 1$, $a_1 = 2$, and $n = 2$ (satisfying $ah(2, 1) = 2 \leq a_1$ and $n > m$), Theorem 3.1 gives $ah(2, 2) = 2$, whereas the right-hand side of Corollary 2.5 evaluates to
  $$\frac{(2 - 1)(2 - 1) - 2}{2 - 1} \cdot 2^{2 - 1} + \frac{2 + 1}{2 - 1} = (-1) \cdot 2 + 3 = 1 < 2.$$
- **Formalization repair & counterexample**:
  - `Papers.arxiv_2410_12192.improved_nonrecursive_upper_bound` in [`Papers/arxiv_2410_12192/GeneralBounds.lean`](Papers/arxiv_2410_12192/GeneralBounds.lean) includes the hypothesis `(hk : 2 < k)` (alongside `(hm : 1 ≤ m)` and `(hmn : m < n)`) and proves the inequality over `ℚ`.
  - `Papers.arxiv_2410_12192.erratum_corollary_2_5_counterexample_k_two` in [`Papers/arxiv_2410_12192/GeneralBounds.lean`](Papers/arxiv_2410_12192/GeneralBounds.lean) formally verifies the counterexample at $k = 2, m = 1, a_1 = 2, n = 2$.

### 2. Typographical Notation in Theorem 1.1

- **Source location**: `Anti_Hales_Jewett_Hypercubes.tex`, line 51 (`arXiv:2410.12192v2`, Theorem 1.1).
- **Note**: In the statement of Theorem 1.1 (Hales–Jewett, 1963), the threshold dimension is written $HJ(k, n)$ rather than $HJ(k, r)$ (where $r$ is the number of colors).
- **Formalization**: `Papers.arxiv_2410_12192.halesJewett_1963` and `Papers.arxiv_2410_12192.halesJewett_1963_iccOne` in [`Papers/arxiv_2410_12192/Basic.lean`](Papers/arxiv_2410_12192/Basic.lean) quantify existentially over the threshold `N₀ : ℕ` depending on `k` and `r` (with `1 ≤ k` reflecting the paper's positive-integer convention).

## Source & Attribution

- **Title**: Rainbow Combinatorial Lines in Hypercubes
- **Author**: Michael Zheng
- **Source**: `arXiv:2410.12192v2` (<https://arxiv.org/abs/2410.12192v2>, submitted `2024-10-15`, updated `2024-10-16`)
- **Original Copyright Notice**: Copyright © 2024 the author(s)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranties**: Provided by the original author(s) without warranties (see Section 5 of the CC BY 4.0 legal code).
- **Modifications / Adaptation Notice**: This Lean 4 formalization is an AI-generated adapted work translating the definitions, theorem statements, constructions, and proofs from `Anti_Hales_Jewett_Hypercubes.tex` into formally checked Lean 4 code, including the `k > 2` domain hypothesis recorded in `## Formalization Notes`.
- **No Endorsement**: No endorsement of this formalization by Michael Zheng or any affiliated institution is implied.
