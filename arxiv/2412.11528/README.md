# Water Cells in Compositions of 1s and 2s (`arXiv:2412.11528`)

## Source & Attribution

- **Title**: *Water Cells in Compositions of 1s and 2s*
- **Author(s)**: Brian Hopkins, Aram Tangboonduangjit
- **Copyright**: Copyright © 2025 Brian Hopkins, Aram Tangboonduangjit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.11528 (`arXiv:2412.11528`); DOI: https://doi.org/10.1080/00150517.2025.2513335; Fibonacci Quart. 63(2) (2025) 400-411
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes `HopTang25.tex` in `namespace Papers.arxiv_2412_11528`. Every definition, running example, figure check (Figures 0–2), table (`wtab`, `wumd`, `wc1ex`, `wc2ex`, `dbij`, `dfbij`), combinatorial bijection, generating function (`\eqref{wcgf}`, `\eqref{w0gf}`, Theorem `wcolgf`, `\eqref{wrs}`, `\eqref{wrd}`, `\eqref{dgf}`), recurrence (`wc1`, `wc2`, and Section 2.2 recurrences for `d(n)`), closed form (`\eqref{df}`), minimal-size bound, and Riordan-array connection (`\eqref{w1+}`) in the paper is proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems or conjectures.

Four minor boundary and typographical discrepancies in the source text are repaired with sharp statements and explicit standard-Lean-axiom counterexamples in [Formalization Notes](#formalization-notes):
- `HopTang25.tex:339`: `|W^i(n, 0)| = ⌈n / 2⌉` holds for all `n ≥ 1`, whereas at `n = 0` the empty composition `(1^0)` belongs to `W^i(0, 0)`, giving `|W^i(0, 0)| = 1 ≠ 0`.
- `HopTang25.tex:546`: `d(n) = d(n - 1) + 2 d(n - 2) - 2 d(n - 3)` holds for all `n ≥ 4`, failing at `n = 3` (`3 ≠ 2`).
- `HopTang25.tex:547`: `d(n) = 2 d(n - 2) + 1` holds for all `n ≥ 3`, failing at `n = 2` (`2 ≠ 3`).
- `HopTang25.tex:573` & `HopTang25.tex:587`: printed denominator `(1 - x - t^2)` for `(1 - t - t^2)` (`line 573`) and printed numerator `1 - t - t^3` for `1 - t + t^3` (`lines 573, 587`).

## Module Map

- [`Papers/arxiv_2412_11528.lean`](Papers/arxiv_2412_11528/): umbrella module re-exporting all 10 submodules below.
- [`WaterCells.lean`](Papers/arxiv_2412_11528/WaterCells.lean): bargraph water-cell capacity `waterCells`, `compCount`, MacMahon conjugate (`fig0`), `C₁₂(n)` via `BoundedComposition n 2` (`card_boundedTwo`, `F_{n+1}`), `WSet n k`, `w n k`, Fibonacci row sums (`sum_w_row`), and Figures 1–2.
- [`NormalForms.lean`](Papers/arxiv_2412_11528/NormalForms.lean): canonical block normal-form equivalences `wZeroEquiv` for `W(n, 0)` and `wPosEquiv` for `W(n, k)` (`k ≥ 1`), and `w_eq_zero_of_lt` (`w(n, k) = 0` for `k ≥ 1`, `n < k + 4`).
- [`ZeroColumn.lean`](Papers/arxiv_2412_11528/ZeroColumn.lean): Section 1 partition/colored-partition examples (`p(4) = 5`, two-colored `2`s in partitions of `4`), weakly unimodal characterization (`wZero_iff_weaklyUnimodal`), colored-partition bijection `wZeroSubColoredPartitionEquiv`, and `\eqref{w0gf}` (`wZero_gf`, `wZero_gf_cleared`, `wZero_gf_cleared_expanded`).
- [`ZeroColumnRecurrences.lean`](Papers/arxiv_2412_11528/ZeroColumnRecurrences.lean): Theorem `wum` (b) (`w_zero_eq_sq_div_four`), Theorem `wum` (c) (`wZeroEquivRecTwo`, `w_zero_rec_two`), and `W^i(n, 0)` / `W^j(n, 0)` with the first bijection of Theorem `wum` (d) (`wZeroEquivInc`).
- [`ZeroColumnTable.lean`](Papers/arxiv_2412_11528/ZeroColumnTable.lean): second bijection of Theorem `wum` (d) (`wZeroEquivNonInc`), linear recurrence (`w_zero_linear_rec`, `w_zero_linear_rec_int`), Table `wumd` (`table_wumd_counts`, `table_wumd_inc_bij`, `table_wumd_nonInc_bij`), `card_wInc`/`card_wInc_eq_ceil` (`n ≥ 1`), `card_wNonInc`, and `n = 0` erratum (`card_wInc_zero_ne`, `card_wInc_zero_ne_ceil`).
- [`ColumnsAndRecurrences.lean`](Papers/arxiv_2412_11528/ColumnsAndRecurrences.lean): verified evaluator `wCompute` and full Table `wtab` (`0 ≤ n ≤ 14`, `0 ≤ k ≤ 10`), Theorem `wcolgf` (`wPosColoredPartitionEquiv`, `wCol_gf`, `wCol_gf_cleared`), minimal-size uniqueness of `(2, 1^k, 2)` in `C₁₂(n)` (`w_min_size_card`, `w_min_size_unique`), and minimal-size uniqueness of `(3, 1, 1, 1, 3)` among all compositions with `6` water cells (`minimal_six_waterCells_all_comp`, `waterCells_nine_eq_six_unique`).
- [`ColumnRecurrences.lean`](Papers/arxiv_2412_11528/ColumnRecurrences.lean): Theorem `wc1` (`wOneStepEquiv`, `w_col_one_rec`, `w_col_one_rec_int`), Table `wc1ex` (`n = 8`), Theorem `wc2` (`wPosStepEquiv`, `w_col_rec`), and Table `wc2ex` (`n = 9, k = 3`).
- [`Diagonals.lean`](Papers/arxiv_2412_11528/Diagonals.lean): diagonal union `D(n)` (`DSet`), diagonal sums `d(n)`, internal-even compositions `C_ie(n)` (`CieSet`) with parity remarks (`cie_even_parity`, `cie_odd_parity`), first bijection of Theorem `dp` (`dEquivCie`, `d_eq_cie`), and Table `dbij` (`n = 8`).
- [`DiagonalClosedForm.lean`](Papers/arxiv_2412_11528/DiagonalClosedForm.lean): parity bijections `cieOddEquiv` and `cieEvenEquiv`, closed form `\eqref{df}` (`d_two_mul_sub_one`, `d_two_mul`, `d_closed_form`), `C_ie(4)`, `C_ie(5)`, Table `dfbij` (`m = 3`), initial values `d(0)..d(9)`, sharp recurrences `d_rec_two_step` (`n ≥ 3`) and `d_linear_rec` (`n ≥ 4`), and boundary counterexamples `d_two_ne_two_mul_d_zero_add_one` and `d_three_ne_linear_rec`.
- [`RiordanAndBivariate.lean`](Papers/arxiv_2412_11528/RiordanAndBivariate.lean): bivariate generating function `\eqref{wcgf}` (`bivariateWaterCellsGF_cleared`, `bivariateWaterCellsGF_eq`) and `z = 1` Fibonacci specialization (`bivariateWaterCellsGF_eval_one`), Riordan subtriangle `\eqref{w1+}` (`waterCellRiordan`) linked to Theorem `wc2`, row sums `\eqref{wrs}` and Section 3 re-derivation of `\eqref{w0gf}`, diagonal sums `\eqref{wrd}`, proof of `\eqref{dgf}` (`d_gf_cleared`, `d_gf`), and refutations of the Section 3 numerator typos (`hopTang_line573_typo_ne`, `hopTang_line587_typo_ne`).

## Canonical Upstream Carriers

| Paper concept | Upstream carrier / API | Source module |
| :--- | :--- | :--- |
| Integer compositions `C(n)` | `Composition n` | `Mathlib.Combinatorics.Enumerative.Composition` |
| MacMahon cut-join conjugate | `cᶜ` via `BooleanAlgebra (Composition n)` | `PaperLib.Combinatorics.Enumerative.Composition` |
| `{1, 2}`-compositions `C₁₂(n)` | `Combinatorics.BoundedComposition n 2` | `PaperLib.Combinatorics.Enumerative.DominanceComposition.Basic` |
| Integer partitions `P(n)` | `Nat.Partition n` | `Mathlib.Combinatorics.Enumerative.Partition.Basic` |
| Colored partitions | `Combinatorics.ColoredPartition α n` | `PaperLib.Combinatorics.Enumerative.ColoredPartition` |
| Weighted partition series | `Combinatorics.weightedPartitionCount`, `PowerSeries.weightedPartitionSeries` | `PaperLib.Combinatorics.Enumerative.WeightedPartition` |
| Geometric power series | `TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one` | `TauCeti.RingTheory.PowerSeries.Geometric` |
| Riordan arrays & FTRA | `Combinatorics.RiordanArray R`, `Combinatorics.invOneSubX R` | `PaperLib.Combinatorics.Riordan.{Basic,Sequence}`, `PaperLib.Combinatorics.RiordanArray.Basic` |
| Fibonacci numbers `F_n` | `Nat.fib n` | `Mathlib.Data.Nat.Fib.Basic` |

## Formalization Notes

All items below concern minor boundary and typographical discrepancies in the compiled source `HopTang25.tex` (`arXiv:2412.11528`, DOI `10.1080/00150517.2025.2513335`). Each item is paired with a formal counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and a sharp repaired statement inside `namespace Papers.arxiv_2412_11528`.

### 1. Boundary condition for `|W^i(n, 0)| = ⌈n / 2⌉` (`HopTang25.tex:339`)

- **Source statement**: Section 2.1 (`HopTang25.tex:339`) states that the increasable subset `W^i(n, 0)` satisfies `|W^i(n, 0)| = ⌈n / 2⌉`. By `HopTang25.tex:291`, `W^i(n, 0)` consists of `(1^n)` together with the compositions in `W(n, 0)` ending in `(2, 1)`. Under the standing `n ≥ 0` convention (`HopTang25.tex:88, 266`), the empty composition `(1^0) = ()` lies in `W^i(0, 0)`.
- **Discrepancy**: At `n = 0`, `|W^i(0, 0)| = 1`, whereas `⌈0 / 2⌉ = 0`. For every `n ≥ 1`, the identity `|W^i(n, 0)| = ⌈n / 2⌉` holds.
- **Counterexamples**: `Papers.arxiv_2412_11528.card_wInc_zero` (`Fintype.card (WInc 0) = 1`), `Papers.arxiv_2412_11528.card_wInc_zero_ne`, and `Papers.arxiv_2412_11528.card_wInc_zero_ne_ceil` in [`ZeroColumnTable.lean`](Papers/arxiv_2412_11528/ZeroColumnTable.lean).
- **Sharp repair**: `Papers.arxiv_2412_11528.card_wInc` (`1 ≤ n → Fintype.card (WInc n) = (n + 1) / 2`) and `Papers.arxiv_2412_11528.card_wInc_eq_ceil` (`1 ≤ n → Fintype.card (WInc n) = Nat.ceil ((n : ℚ) / 2)`), along with the complementary count `Papers.arxiv_2412_11528.card_wNonInc`.

### 2. Starting index for the linear recurrence of `d(n)` (`HopTang25.tex:546`)

- **Source statement**: Section 2.2 (`HopTang25.tex:545–547`) states that the generating function `\eqref{dgf}` yields `d(n) = d(n - 1) + 2 d(n - 2) - 2 d(n - 3)` for `n ≥ 3`.
- **Discrepancy**: With `d(0) = 1`, `d(1) = 1`, `d(2) = 2`, and `d(3) = 3`, evaluating the right-hand side at `n = 3` gives `d(2) + 2 d(1) - 2 d(0) = 2 + 2 - 2 = 2 ≠ 3 = d(3)`. Because the numerator `1 - q^2 + q^3` of `\eqref{dgf}` (`HopTang25.tex:453`) has degree `3`, the homogeneous linear recurrence induced by its denominator `1 - q - 2 q^2 + 2 q^3` holds starting from `n ≥ 4`.
- **Counterexample**: `Papers.arxiv_2412_11528.d_three_ne_linear_rec` (`(d 3 : ℤ) ≠ d 2 + 2 * d 1 - 2 * d 0`) in [`DiagonalClosedForm.lean`](Papers/arxiv_2412_11528/DiagonalClosedForm.lean).
- **Sharp repair**: `Papers.arxiv_2412_11528.d_linear_rec` (`4 ≤ n → d n + 2 * d (n - 3) = d (n - 1) + 2 * d (n - 2)`) and `Papers.arxiv_2412_11528.d_linear_rec_int` (`4 ≤ n → (d n : ℤ) = d (n - 1) + 2 * d (n - 2) - 2 * d (n - 3)`).

### 3. Starting index for the two-step recurrence `d(n) = 2 d(n - 2) + 1` (`HopTang25.tex:547`)

- **Source statement**: Section 2.2 (`HopTang25.tex:547`) states `d(n) = 2 d(n - 2) + 1` for `n ≥ 2` as a consequence of `\eqref{df}`.
- **Discrepancy**: The closed form `\eqref{df}` holds for `n ≥ 1`, while `d(0) = 1` (`HopTang25.tex:88, 439`). At `n = 2`, `d(2) = 2`, whereas `2 d(0) + 1 = 2(1) + 1 = 3`. For all `n ≥ 3`, the relation holds.
- **Counterexample**: `Papers.arxiv_2412_11528.d_two_ne_two_mul_d_zero_add_one` (`d 2 ≠ 2 * d 0 + 1`) in [`DiagonalClosedForm.lean`](Papers/arxiv_2412_11528/DiagonalClosedForm.lean).
- **Sharp repair**: `Papers.arxiv_2412_11528.d_rec_two_step` (`3 ≤ n → d n = 2 * d (n - 2) + 1`).

### 4. Typographical variable and sign errors in Section 3 (`HopTang25.tex:573, 587`)

- **Source statements**:
  - `HopTang25.tex:573` prints `(1 - x - t^2)` instead of `(1 - t - t^2)` in the denominator from `\eqref{wrs}` (`HopTang25.tex:565`), and prints `1 - t - t^3` for the numerator of `\eqref{w0gf}` instead of `1 - t + t^3` (cf. `HopTang25.tex:263`).
  - `HopTang25.tex:587` carries the same `1 - t - t^3` numerator typo into the combination of `\eqref{w0gf}` and `\eqref{wrd}` proving `\eqref{dgf}`.
- **Discrepancy**: In `(∑ w(n, 0) t^n) * (1 - 2 t + 2 t^3 - t^4)`, the coefficient of `t^3` is `+1` rather than `-1`. Likewise, combining `(1 - t - t^3)/(1 - 2t + 2t^3 - t^4)` with `t^6 / ((1 - t)^3 (1 + t) (1 - 2 t^2))` yields `(1 - t^2 - t^3 + ...)` with coefficient `1` rather than `3` at `t^3` after clearing factors; replacing `1 - t - t^3` with `1 - t + t^3` gives the exact identity `\eqref{dgf}`.
- **Counterexamples**: `Papers.arxiv_2412_11528.hopTang_line573_typo_ne` and `Papers.arxiv_2412_11528.hopTang_line587_typo_ne` in [`RiordanAndBivariate.lean`](Papers/arxiv_2412_11528/RiordanAndBivariate.lean).
- **Correct identities formalized**: `Papers.arxiv_2412_11528.wZero_gf_from_riordan`, `Papers.arxiv_2412_11528.d_gf_cleared`, and `Papers.arxiv_2412_11528.d_gf` in [`RiordanAndBivariate.lean`](Papers/arxiv_2412_11528/RiordanAndBivariate.lean) (alongside `Papers.arxiv_2412_11528.wZero_gf_cleared_expanded` in [`ZeroColumn.lean`](Papers/arxiv_2412_11528/ZeroColumn.lean)).
