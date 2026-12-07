# On the Advice Complexity of Online Matching on the Line (`arXiv:2408.11161`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Advice Complexity of Online Matching on the Line* by Béla Csaba
and Judit Nagy-György (`arXiv:2408.11161`, DMTCS vol. 26:3, 2024,
DOI `10.46298/dmtcs.14125`). Every compiled result in the paper (Propositions 1–2, Theorems 3–5,
Corollary 6, and Theorem 7) is proved in `namespace Papers.arxiv_2408_11161` unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with a concrete
`(2n - 1)`-competitive online baseline algorithm (`permutationAlg`) and compiling witnesses for all
Section 3 boundary refinements.

## Source & Attribution

- **Title**: *On the Advice Complexity of Online Matching on the Line*
- **Author(s)**: Béla Csaba, Judit Nagy-György
- **Copyright**: Copyright © 2024 Béla Csaba, Judit Nagy-György (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.11161 (`arXiv:2408.11161v4`); DOI: https://doi.org/10.46298/dmtcs.14125
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2408_11161.lean`: root export module.
- `Papers/arxiv_2408_11161/Defs.lean`: online minimum matching on `ℝ` (`matchingCost`,
  `optimalCost`, `IsOptimalMatching`), Propositions 1–2, monotone optimal matching
  (`monotoneMatching`), advice-free online algorithms (`OnlineAlg`, `OnlineAlg.IsCompetitive`),
  and prefix-free advice-tape online algorithms (`OnlineAdviceAlg`, `OnlineAdviceAlg.HasRun`).
- `Papers/arxiv_2408_11161/AlgorithmLR.lean`: Algorithm `LR` (`algorithmLR`) and Theorem 3.
- `Papers/arxiv_2408_11161/LRBudget.lean`: left-budget simulation of `LR` (`lrRunWithBudget`)
  maintaining exact optimality in the presence of coincident requests and servers.
- `Papers/arxiv_2408_11161/LowerBound.lean`: recursive hard family `I_n` (`hardFamily`,
  cardinality `2^(n - 1)`), prefix-free advice map, Kraft inequality bound, and Theorem 4.
- `Papers/arxiv_2408_11161/DivideCore.lean`: server/request block partition, fixed-width binary
  advice encoding (`encodeDivideAdvice`, `decodeDivideAdvice`), and closed-form marked/unmarked
  server characterization.
- `Papers/arxiv_2408_11161/DivideRouting.lean`: causal online request routing
  (`routedUnmarkedPrefix`, `isRoutedUnmarked`), advice construction (`buildDivideAdvice`), and
  exact marked/unmarked cardinality equalities.
- `Papers/arxiv_2408_11161/DivideCost.lean`: exact optimal-cost partition
  (`optimalCost_partition_eq`) across the marked subproblem and the `k` unmarked block subproblems,
  plus left-budget validity (`validLeftBudget_divideBudget`).
- `Papers/arxiv_2408_11161/Divide.lean`: Algorithm `DIVIDE_k` (`algorithmDivide`), Theorem 5, and
  Corollary 6.
- `Papers/arxiv_2408_11161/Rescale.lean`: Algorithm `RESCALE` (`algorithmRescale`), exact
  rescaling distortion inequalities (`matchingCost_rescale_bounds`, `optimalCost_rescale_le`), and
  Theorem 7.
- `Papers/arxiv_2408_11161/Witnesses.lean`: concrete `(2n - 1)`-competitive KMV permutation
  algorithm (`permutationAlg`), non-degenerate joint non-vacuity witnesses
  (`witness_section3_joint`), and compiling witnesses for the Section 3 notes below.

## Upstream Declarations Reused

- `Mathlib.InformationTheory.Coding.PrefixFree` (`InformationTheory.IsPrefixFree`) and
  `Mathlib.InformationTheory.Coding.Kraft`
  (`InformationTheory.IsPrefixFree.finsetSum_one_div_card_pow_length_le_one`) for the advice-tape
  prefix-free lower bound in `LowerBound.lean`.
- `Mathlib.Data.Fin.Tuple.Sort` (`Tuple.sort`, `Tuple.monotone_sort`, `Tuple.unique_monotone`)
  for monotone optimal matchings on the real line.
- `Mathlib.Analysis.SpecialFunctions.Log.Base` (`Real.logb`) for base-2 logarithmic advice bounds.
- `CslibFrontier.Algorithms.Lean.Huffman.Kraft` (`Cslib.Algorithms.Lean.Huffman.bitsOfNat`,
  `natOfBits`, `length_bitsOfNat`, `natOfBits_bitsOfNat`) for fixed-width binary encoding/decoding
  of the `DIVIDE_k` advice header in `DivideCore.lean`.

## Result Mapping

| Source result (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2408_11161` | Notes |
| :--- | :--- | :--- |
| Proposition 1 (`\label{order}`, `main.tex:75-81`) | `proposition_order`, `optimal_matching_order_left`, `optimal_matching_order_right` | Exact 1:1 match (`Defs.lean`). |
| Proposition 2 (`\label{switch}`, `main.tex:99-103`) | `proposition_switch` | Exact 1:1 match (`Defs.lean`). |
| Theorem 3 (`main.tex:128-130`) | `theorem_lr_optimal_and_advice` | `algorithmLR` reads at most `n - 1` bits and is 1-competitive (`AlgorithmLR.lean`). |
| Theorem 4 (`main.tex:142-144`) | `theorem_optimal_advice_lower_bound`, `exists_instance_optimal_advice_ge` | Every optimal `OnlineAdviceAlg` reads at least `n - 1` bits on some instance in `hardFamily n` (`LowerBound.lean`). |
| Theorem 5 (`\label{main}`, `main.tex:231-233`) | `theorem_divide_competitive_and_advice`, `theorem_divide_competitive_of_dvd`, `theorem_divide_real_log_advice` | General `c ⌈n/k⌉` ratio (`c (n / k)` when `k ∣ n`) and explicit `≤ 11 k (log₂ N + log₂ n)` advice bound (`Divide.lean`); see Formalization Notes. |
| Corollary 6 (`main.tex:253-255`) | `corollary_divide_poly_N`, `corollary_divide_poly_N_of_dvd` | For `N = n^d` (`d ≥ 1`), advice is at most `(4 d + 11) k log₂ n` (`Divide.lean`). |
| Theorem 7 (`main.tex:260-262`) | `theorem_rescale_competitive_and_advice`, `theorem_rescale_competitive_const_additive`, `theorem_rescale_competitive_of_dvd` | Arbitrary real servers and requests; additive error `(c ⌈n/k⌉ + 1)/n² + k b/n³`, bounded by constant `C + 1 + b` under `c m ≤ C m²`, and advice `≤ 55 k (log₂ (max 1 (s_n - s_1)) + log₂ n)` (`Rescale.lean`); see Formalization Notes. |
| Online baseline & witnesses (`main.tex:45`) | `permutationAlg`, `permutationAlg_isCompetitive`, `witness_section3_joint` | Concrete `(2n - 1, 0)`-competitive deterministic online algorithm inhabiting Section 3 hypotheses (`Witnesses.lean`). |

## Formalization Notes

All seven main theorems and propositions of `arXiv:2408.11161` hold as stated asymptotically, and
Section 2 (Propositions 1–2 and Theorems 3–4) formalizes verbatim. While formalizing the detailed
Section 3 algorithm descriptions (`DIVIDE_k` and `RESCALE`), we recorded five boundary and
bookkeeping refinements needed to make the constructions completely airtight for all parameters;
three of these are illustrated by compiling witnesses under standard Lean axioms in
`Papers/arxiv_2408_11161/Witnesses.lean`:

1. **Block-partition indexing and non-divisibility (`main.tex:189, 232`)**: The index range
   `1 ≤ j ≤ k - ℓ - 1` in `main.tex:189` stops one block short of `S_k` (it should be
   `1 ≤ j ≤ k - ℓ`), and when `k ∤ n` the first `n % k` blocks contain `⌈n/k⌉` servers while the
   remaining blocks contain `⌊n/k⌋` servers. We formalize the full `k`-block partition
   (`blockSize`, `serverBlock`), assume monotonicity of the subroutine's competitive ratio `c`
   (`hc_mono : Monotone c`), and prove the general ratio `c ((n + k - 1) / k)` alongside the exact
   `c (n / k)` specialization (`theorem_divide_competitive_of_dvd`,
   `corollary_divide_poly_N_of_dvd`, `theorem_rescale_competitive_of_dvd`) when `k ∣ n`.

2. **Fixed-width advice bit-counts (`main.tex:196, 200, 204, 209`)**: Encoding integer parameters
   in `{0, …, N}` or `{0, …, n}` requires `⌊log₂ M⌋ + 1` bits (`bitWidth M = Nat.log 2 M + 1`)
   rather than `⌊log₂ M⌋` bits (since `2^⌊log₂ M⌋ ≤ M < M + 1`). Using `bitWidth` preserves the
   `O(k (log N + log n))` advice complexity with explicit constant `11`
   (`divideAdviceBits_le_real_log`).

3. **Boundary clamping at `0` and `N` (`main.tex:196, 200, 204, 223–227`)**: In `main.tex:200, 204`,
   when a block `B_i` has a crossing request at coordinate `≤ 0`, `q_{i, R}` is clamped to `0` and
   reset to `-∞`, while the First Marking Procedure is guarded by `q_{i, R} > 0` and marks requests
   satisfying `r_j > q_{i, R}`. As witnessed by
   `Papers.arxiv_2408_11161.divide_boundary_split_suboptimal` on `s = (1, 2, 10, 11)` (`N = 12`,
   `k = 2`) and `r = (-10, -5, -1, 5)`, marking the first two requests `(-10, -5)` in `(-∞, 6]`
   yields split optimal cost `41 > 35 = optimalCost s r`. Clamping all request coordinates to
   `[0, N]` (`clampNat N`) and applying the same boundary tie-counter mechanism (`d_{b, R}`,
   `d_{b, L}`) uniformly at `0` and `N` restores exact optimal-cost additivity
   (`optimalCost_partition_eq`) via Proposition 2.

4. **Coincident boundary values and `LR` tie-breaking (`main.tex:201–227, 250`)**: Two edge cases
   arise when requests coincide with boundary thresholds or marked servers: (i) when
   `q_{b, L} = q_{b, R}` in an interior block `B_b`, the left and right boundary tie-counters
   refer to the same coordinate, which we disambiguate with a single overlap count `eOverlap` per
   block; and (ii) when a marked request coincides with a marked server, running `algorithmLR` on a
   static direction tape that deletes unused bits (`main.tex:223–226`, where "algorithm `A` did not
   read any bits" refers to `LR`) can be strictly suboptimal. This is witnessed by
   `Papers.arxiv_2408_11161.lr_static_bit_suboptimal_on_coincident`: on `s_M = (1, 5, 9)` and
   `r_M = (5, 5, 6)` (which arises as the marked subproblem of `s = (1, 5, 5, 9)`,
   `r = (5, 5, 5, 6)`, `k = 4`), `algorithmLR` matches `r_0 = 5` to `s = 5` with `0` bits and then
   reads the right-direction bit for `r_1 = 5`, yielding cost `9 > 7 = optimalCost s_M r_M`.
   Simulating `LR` with a per-coordinate left-budget (`LRBudget.lrRunWithBudget`) using one extra
   bit per interior block (`bRightZero`) preserves exact optimality (`lrRunWithBudget_optimal`)
   within the same `O(k (log N + log n))` advice budget.

5. **Rescaling span `N` and distortion arithmetic (`main.tex:258, 267–273`)**: The formula
   `N = ⌈s'_n - s'_1⌉ - 2` in `main.tex:258` does not satisfy `s'_n ≤ N - 1`: as witnessed by
   `Papers.arxiv_2408_11161.rescale_N_minus_two_invalid`, for `n = 2` and `s = (0, 1)` we have
   `s'_2 = 9 > 6 = ⌈s'_2 - s'_1⌉₊ - 2`. Setting `rescaleN s = ⌈s'_n - s'_1⌉₊ + 2` ensures
   `1 = s'_1 ≤ s'_n ≤ N - 1` unconditionally (`rescaleServer_zero`, `rescaleServer_last_le`).
   Furthermore, the intermediate inequalities in `main.tex:267–271` invert `I`/`I'` and record
   `1 / n²` in place of `n`; the exact distortion bounds
   `n³ · cost(I) - n ≤ cost(I') ≤ n³ · cost(I) + n` (`matchingCost_rescale_bounds`) yield the
   exact additive term `(c ⌈n/k⌉ + 1) / n² + k · b / n³`
   (`theorem_rescale_competitive_and_advice`), which is bounded by the uniform constant
   `C + 1 + b` whenever `c m ≤ C m²` (`theorem_rescale_competitive_const_additive`), and writing
   `log₂ (max 1 (s_n - s_1))` avoids negative or undefined logarithms when `s_n - s_1 < 1`.
