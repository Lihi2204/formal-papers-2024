# Total Positivity of Almost-Riordan Arrays (`arXiv:2406.03774`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tian-Xiao He and Roksana Słowik, *Total Positivity of Almost-Riordan
Arrays*, *Graphs and Combinatorics* (2025), DOI `10.1007/s00373-025-02979-6` (`arXiv:2406.03774v1`).
All definitions, propositions, theorems, corollaries, and examples are formalized and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Tian-Xiao He and Roksana Słowik, *Total Positivity of Almost-Riordan Arrays*,
`arXiv:2406.03774v1` (`main.tex`), *Graphs and Combinatorics*
(2025), DOI `10.1007/s00373-025-02979-6`.

While formalizing Sections 3.2 and 3.3, two algebraic boundary conditions in the tridiagonal
production-matrix criteria (Theorems 3.2, 3.3, and 3.6, propagating into the parametric region
formulas of Examples 3.9 and 3.10) were identified, paired with compiling counterexamples under
standard Lean axioms, and given exact necessary-and-sufficient repairs; all eight concrete numerical
almost-Riordan arrays in Examples 3.7–3.10 satisfy the repaired criteria and are proved totally
nonnegative. All counterexamples and sharp repairs cited below are proved under standard Lean axioms
in `Papers/arxiv_2406_03774/Section3.lean` and `Papers/arxiv_2406_03774/Examples.lean`.

### 1. Row-`1` Contiguous Principal Minors When `w₀ = 0` (Theorem 3.2 and `w₀ = 0` boundary of Theorems 3.3 and 3.6)

- **Source statement**: Theorem 3.2 (`main.tex:602–611`, together with the boundary case `w₀ = 0`
  of Theorem 3.3, `main.tex:643–652`, and Theorem 3.6, `main.tex:689–697`) assumes
  `a₀, a₁, a₂, z₀, z₁, z₂, w₀, w₁ ≥ 0` and `a₁^2 = 4 a₀ a₂` and checks only the leading principal
  minors `det(J_n)` (`i₀ = 0`, Eq. (22), `main.tex:553–558`), yielding the conditions
  `w₀ z₁ - w₁ z₀ ≥ 0` and `(w₀ z₁ - w₁ z₀) a₁ - 2 w₀ z₂ a₀ ≥ 0`.
- **Discrepancy**: Pinkus's Jacobi criterion (Pinkus [2010, Theorem 4.3], cited at `main.tex:526`)
  requires nonnegativity of *all contiguous* principal minors (`i₀ ≥ 0`), not solely leading
  principal minors (`i₀ = 0`). Whenever `w₀ > 0`, `(w₀ z₁ - w₁ z₀) r_+ - w₀ z₂ a₀ ≥ 0` implies
  `w₀ (z₁ r_+ - z₂ a₀) ≥ w₁ z₀ r_+ ≥ 0` and hence `z₁ r_+ - z₂ a₀ ≥ 0`, so the `i₀ = 1` contiguous
  principal minors `z₁ det(T_{m+1}) - z₂ a₀ det(T_m)` are automatically nonnegative. When `w₀ = 0`
  (permitted by `w₀ ≥ 0`), however, `w₀ z₂ a₀ = 0` leaves `z₁ r_+ - z₂ a₀` unconstrained: at
  `(a₀, a₁, a₂, z₀, z₁, z₂, w₀, w₁) = (1, 2, 1, 1, 1, 4, 0, 0)` with `d₀ = 1`, the reconstructed
  array `(d | g, f)` is normalized (`d(0) = g(0) = [t^1] f = 1`), yet the `2 × 2` contiguous
  principal minor `det(J[{1, 2} | {1, 2}]) = z₁ a₁ - z₂ a₀ = -2 < 0` and the minor
  `det((d | g, f)[{2, 3} | {1, 2}]) = -2 < 0` are both negative.
- **Lean counterexample**: `Papers.arxiv_2406_03774.thm_one_root_literal_counterexample`.
- **Sharp repair**:
  - General `w₀ ≥ 0`: adding `0 ≤ z₁ a₁ - 2 z₂ a₀` yields
    `Papers.arxiv_2406_03774.isTotallyNonneg_almostRiordan_of_one_root`.
  - Strict `w₀ > 0`: the original inequalities of Theorem 3.2 suffice unchanged, formalized as
    `Papers.arxiv_2406_03774.isTotallyNonneg_almostRiordan_of_one_root_w0_pos`.

### 2. Asymptotic Toeplitz Determinant Ratio When `a₁^2 - 4 a₀ a₂ > 0` (Theorems 3.3 and 3.6; Examples 3.9 and 3.10)

- **Source statements**:
  - Theorem 3.3 (`main.tex:643–652`) and Theorem 3.6 (`main.tex:689–697`) state that for
    `a₁^2 - 4 a₀ a₂ > 0`, nonnegativity of `w₀ z₁ - w₁ z₀` and
    `det(J_3) = (w₀ z₁ - w₁ z₀) a₁ - w₀ z₂ a₀` suffices (and is necessary and sufficient for `J`
    in Theorem 3.6) for total positivity.
  - Applying Theorem 3.6 to `AZW₃(α, β)` (`α > 2`) in Example 3.9 (`main.tex:886–900`) gives
    `0 ≤ β ≤ 1 - 1/α`, and applying Theorem 3.6 to `AZW₄(α, β)` (`2 < α ≤ 3`) in Example 3.10
    (`main.tex:962–975`) gives `0 ≤ β ≤ 1 - α/3`.
- **Discrepancy**: For `n = m + 3 ≥ 3`, Eq. (22) (`main.tex:557`) gives
  `det(J_{m+3}) = (w₀ z₁ - w₁ z₀) det(T_{m+1}) - w₀ z₂ a₀ det(T_m)`. When `a₀ a₂ > 0` and
  `a₁^2 - 4 a₀ a₂ > 0`, the ratio `det(T_{m+1}) / det(T_m)` is strictly decreasing from `a₁` (`m =
  0`) to the dominant characteristic root
  `r_+ = (a₁ + √(a₁^2 - 4 a₀ a₂)) / 2 < a₁`. Consequently, `det(J_3) ≥ 0` does not imply
  `det(J_n) ≥ 0` for `n ≥ 4`:
  1. At `(a₀, a₁, a₂, z₀, z₁, z₂, w₀, w₁) = (1, 3, 1, 1, 1, 1, 1, 2/3)` (i.e., `AZW₃(3, 2/3)` in
     Example 3.9 with `d₀ = 1`), all eight parameters are strictly positive, `a₁^2 - 4 a₀ a₂ = 5 >
     0`, `w₀ z₁ - w₁ z₀ = 1/3 > 0`, and `det(J_3) = 0 ≥ 0`, yet `det(J_4) = -1/3 < 0` and
     `det((d | g, f)[{1, 2, 3, 4} | {0, 1, 2, 3}]) = -1/3 < 0`.
  2. In Example 3.10 (`AZW₄(α, β)`), `w₀ z₁ - w₁ z₀ = 2/3` gives the exact upper bound
     `β ≤ (2/3) r_+ = (α + √(α^2 - 4)) / 3`, which strictly contains `0 ≤ β ≤ 1 - α/3` on
     `2 < α ≤ 3` (for example, at `(α, β) = (3, 1/2)`, `1/2 > 1 - 3/3 = 0` while `J` is totally
     nonnegative). Every `(α, β)` in the paper's stated region `0 ≤ β ≤ 1 - α/3` does yield a
     totally nonnegative production matrix and almost-Riordan array, and all eight concrete
     numerical instances in Examples 3.7–3.10 lie inside the true feasible regions.
- **Lean counterexamples**:
  - `Papers.arxiv_2406_03774.thm_3_4_literal_counterexample` (Theorem 3.6),
  - `Papers.arxiv_2406_03774.thm_two_roots_literal_counterexample` (Theorem 3.3),
  - `Papers.arxiv_2406_03774.azw3_literal_bound_counterexample` (Example 3.9),
  - `Papers.arxiv_2406_03774.azw4_literal_converse_counterexample` (Example 3.10).
- **Sharp repairs**:
  - `Papers.arxiv_2406_03774.isTotallyNonneg_tridiagProductionMatrix_iff`,
    `Papers.arxiv_2406_03774.isTotallyNonneg_tridiagProductionMatrix_iff_of_discrim_ne_zero`, and
    `Papers.arxiv_2406_03774.isTotallyNonneg_tridiagProductionMatrix_iff_of_w0_pos` (Theorem 3.6),
  - `Papers.arxiv_2406_03774.isTotallyNonneg_almostRiordan_of_two_roots` and
    `Papers.arxiv_2406_03774.isTotallyNonneg_almostRiordan_of_two_roots_w0_pos` (Theorem 3.3),
  - `Papers.arxiv_2406_03774.azw3_isTotallyNonneg_iff` and
    `Papers.arxiv_2406_03774.azw3_concrete_arrays_tp` (Example 3.9),
  - `Papers.arxiv_2406_03774.azw4_isTotallyNonneg_iff`,
    `Papers.arxiv_2406_03774.azw4_paper_region_sufficient`, and
    `Papers.arxiv_2406_03774.azw4_concrete_arrays_tp` (Example 3.10).

### 3. Minor Arithmetic Slip in the Complex-Root Illustration (Example 3.5, `main.tex:684`)

- **Source statement**: Example 3.5 (following Theorem 3.4, `main.tex:683–685`) writes that for
  `a₀ = 2, a₁ = 3, a₂ = 5`, `det(T_2) = -4`.
- **Correction**: By Eq. (23) (`main.tex:564–571`), `T_2 = [[a₁, a₀], [a₂, a₁]] = [[3, 2], [5, 3]]`,
  whose determinant is `a₁^2 - a₀ a₂ = 9 - 10 = -1` (omitting the `1 / 2^2 = 1/4` factor from
  `((3 + i√31)^3 - (3 - i√31)^3) / (2 i√31) = -4` gave `-4`; the qualitative conclusion
  `det(T_2) < 0` is unaffected). Formalized in
  `Papers.arxiv_2406_03774.example_tridiagToeplitz_complex_roots`.

## Source & Attribution

- **Title**: *Total Positivity of Almost-Riordan Arrays*
- **Author(s)**: Tian-Xiao He, Roksana Słowik
- **Copyright**: Copyright © 2025 Tian-Xiao He, Roksana Słowik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.03774 (`arXiv:2406.03774v1`); DOI: https://doi.org/10.1007/s00373-025-02979-6; Graphs and Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Terminology

Following Karlin (1968) and Pinkus (2010), the paper uses *totally positive (TP)* to mean that all
minors of all orders are **nonnegative** (`0 ≤ det`, `main.tex:105`). In `Mathlib` and
`PaperLib`, this property is represented by `Matrix.IsTotallyNonneg` (whereas
`Matrix.IsTotallyPositive` denotes strict positivity `0 < det`).

An *almost-Riordan array* `(d | g, f)` modifies a proper Riordan array `(g, f)` by placing an
independent formal power series `d(t)` in column `0` while shifting the Riordan columns `g(t) f(t)^k`
down and right as `t g(t) f(t)^k` in columns `k + 1` (`k ≥ 0`). Proper normalized almost-Riordan
arrays form a group `aℛ` containing the normalized quasi-Riordan group `qℛ` (`f(t) = t`) as a
normal subgroup, factor as `(d | g, f) = [d, t g](1 | 1, f)`, and admit an upper-Hessenberg
production matrix `J` governed by three characteristic power series `(A, Z, W)`.

## Module Structure

- **Shared `PaperLib` foundations**:
  - `PaperLib.Analysis.TotalPositivity.JacobiTridiagonal`: Pinkus's contiguous-principal-minor
    criterion for finite and infinite tridiagonal (Jacobi) matrices (`Matrix.IsTridiagonal`,
    `Matrix.IsInfTridiagonal`), tridiagonal Toeplitz determinant formulas
    (`Matrix.tridiagonalToeplitz`), and negative-discriminant Chebyshev sign oscillation.
  - `PaperLib.Combinatorics.Riordan.AlmostRiordan`: almost-Riordan matrices
    `Combinatorics.almostRiordanMatrix`, the First Fundamental Theorem and group structure of
    `Combinatorics.QuasiRiordanArray`, the proper almost-Riordan group
    `Combinatorics.AlmostRiordanArray` and its normal quasi-Riordan subgroup, semidirect matrix
    factorization, and the `(A, Z, W)`-sequence production-matrix identity.
- **Paper modules (`namespace Papers.arxiv_2406_03774`)**:
  - `Papers/arxiv_2406_03774/Defs.lean`: Section 1.
  - `Papers/arxiv_2406_03774/Section2.lean`: Section 2.
  - `Papers/arxiv_2406_03774/Section3.lean`: Subsections 3.1 and 3.2 (production-matrix transfer,
    tridiagonal production matrices, generating-series reconstruction, counterexamples, and sharp
    repairs).
  - `Papers/arxiv_2406_03774/Examples.lean`: Subsections 3.3 and 3.4 (`AZW₁`–`AZW₄` parametric
    families, concrete numerical arrays, and the counterexample to the converse of Proposition 3.1).
  - `Papers/arxiv_2406_03774.lean`: Umbrella entry point re-exporting all four paper modules.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2406_03774` |
| :--- | :--- |
| §1 PF Toeplitz criterion & `ℱ_k` (`L105–120`) | `MemFormalOrder`, `IsPolyaFreqSeries`, `isPolyaFreqSeries_iff_lowerToeplitz` |
| Definition 1.1, Eqs. (2)–(3) (`L121–135`) | `almostRiordan_block_decomp`, `almostRiordan_appell_reduction` |
| Theorem 1.2, Eq. (4) (`L138–144`) | `almostRiordanGroup_mul_eq` |
| Definition 1.3, Eqs. (5)–(8) (`L148–173`) | `quasiRiordan_as_almostRiordan`, `riordan_eq_quasiRiordan_ltMul_blockOne` |
| Theorem 1.4 & Eqs. (9)–(11) (`L177–205`) | `quasiRiordan_fftqra`, `quasiRiordanGroup_mul_eq`, `quasiRiordanSubgroup_normal_in_almostRiordan`, `isTotallyNonneg_riordan_of_quasiRiordan` |
| Eqs. (12)–(17) & Pascal check (`L210–228`) | `almostRiordan_aSeries_formula`, `almostRiordan_zSeries_formula`, `almostRiordan_wSeries_formula`, `quasiRiordan_azw_formulas`, `quasiRiordan_pascal_azw_eq_one` |
| Proposition 2.1 (`L238–240`) | `isTotallyNonneg_riordan_of_almostRiordan` |
| Proposition 2.2 & PF specialization (`L250–255`) | `isTotallyNonneg_almostRiordan_one_iff`, `isTotallyNonneg_almostRiordan_one_of_isPolyaFreq` |
| Example 2.3 & bidiagonal `[1 + d₁ t, f₁ t + f₂ t^2]` (`L258–301`) | `example_polyaFreq_almostRiordan_not_tp`, `isTotallyNonneg_quasiRiordan_linear_quadratic` |
| Theorem 2.4 (`L308–349`) | `isTotallyNonneg_almostRiordan_X_mul_add_const`, `isTotallyNonneg_almostRiordan_X_mul_add_const_of_nonneg` |
| Theorem 2.5 (`L354–398`) | `isTotallyNonneg_almostRiordan_linear` |
| Proposition 2.6, Eqs. (18)–(19) (`L407–432`) | `almostRiordan_semidirect_factorization` |
| Corollary 2.7 (`L438–441`) | `isTotallyNonneg_almostRiordan_of_isPolyaFreq_and_quasiRiordan` |
| Example 2.8 & constant-`g` remark (`L445–490`) | `isTotallyNonneg_unitQuasiProductionMatrix_iff`, `isTotallyNonneg_almostRiordan_geom_ratio`, `unitQuasiProduction_const_g_characterization` |
| Proposition 3.1, Eqs. (20)–(21) (`L515–521`) | `isTotallyNonneg_almostRiordan_and_riordan_of_productionMatrix`, `isTotallyNonneg_almostRiordanArray_of_productionMatrix` |
| Eqs. (22)–(24) (`L540–598`) | `tridiagProductionMatrix`, `isInfTridiagonal_tridiagProductionMatrix`, `det_tridiagProductionMatrix_leading`, `det_tridiagProductionMatrix_row_one`, `det_tridiagonalToeplitz_closed_forms` |
| Theorem 3.2 (`L602–639`) | `thm_one_root_literal_counterexample`, `isTotallyNonneg_almostRiordan_of_one_root`, `isTotallyNonneg_almostRiordan_of_one_root_w0_pos` |
| Theorem 3.3 (`L643–656`) | `thm_two_roots_literal_counterexample`, `isTotallyNonneg_almostRiordan_of_two_roots`, `isTotallyNonneg_almostRiordan_of_two_roots_w0_pos` |
| Theorem 3.4 & Example 3.5 (`L660–685`) | `exists_det_tridiagToeplitz_neg_of_discrim_neg`, `example_tridiagToeplitz_complex_roots` |
| Theorem 3.6 (`L689–697`) | `thm_3_4_literal_counterexample`, `isTotallyNonneg_tridiagProductionMatrix_iff`, `isTotallyNonneg_tridiagProductionMatrix_iff_of_discrim_ne_zero`, `isTotallyNonneg_tridiagProductionMatrix_iff_of_w0_pos` |
| Eqs. (25)–(28) (`L701–710`) | `tridiagReconstructF`, `tridiagReconstructDenom`, `tridiagReconstructD`, `tridiagReconstructG`, `tridiagReconstruct_formulas`, `tridiagReconstruct_ltMul_productionMatrix` |
| Example 3.7 (`L719–807`) | `azw1ProductionMatrix`, `azw1_isTotallyNonneg_iff`, `azw1_concrete_arrays_tp` |
| Example 3.8 (`L809–884`) | `azw2ProductionMatrix`, `azw2_isTotallyNonneg_iff`, `azw2_concrete_arrays_tp` |
| Example 3.9 (`L886–960`) | `azw3ProductionMatrix`, `azw3_literal_bound_counterexample`, `azw3_isTotallyNonneg_iff`, `azw3_concrete_arrays_tp` |
| Example 3.10 (`L962–1033`) | `azw4ProductionMatrix`, `azw4_isTotallyNonneg_iff`, `azw4_paper_region_sufficient`, `azw4_literal_converse_counterexample`, `azw4_concrete_arrays_tp` |
| Example 3.11 (`L1042–1080`) | `isPolyaFreqSeries_two_X_add_X_sq`, `isTotallyNonneg_almostRiordan_linear_two_X_add_X_sq`, `converse_prop_3_1_counterexampleArray`, `converse_prop_3_1_counterexample` |
