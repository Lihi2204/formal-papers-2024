# Investigation of Determinants of Fibonacci-Hessenberg-Lorentz Matrices and Special Number Sequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies appear in the compiled LaTeX source of Gokcan and Deger, *Investigation of Determinants of Fibonacci-Hessenberg-Lorentz Matrices and Special Number Sequences*, `arXiv:2410.22915v1` (`sn-article.tex`). Each item is witnessed by a compiling disproof on `Matrix (Fin n) (Fin n) ℤ` in [`ErrataCounterexamples.lean`](Papers/arxiv_2410_22915/ErrataCounterexamples.lean) and proved in sharp form in the main modules.

### 1. Section 1, Equation (7) & Table 1 (`D_{n,t}`, lines 229–230 and 380–384)

- **Source statement:** For `n = 3`, `arXiv:2410.22915v1` states `|D_{3,t}| = 3t + 5` and lists values `2, 5, 8, 11` for `t = -1, 0, 1, 2`.
- **Discrepancy:** Evaluating `|D_{n,t}| = F_{2n - 1} t + F_{2n}` at `n = 3` gives `F_5 t + F_6 = 5t + 8` rather than `3t + 5`, yielding `3, 8, 13, 18` for `t = -1, 0, 1, 2`.
- **Formalized counterexample & repair:** `errata_matrixD_three_ne`, `errata_matrixD_three_tab1` (`ErrataCounterexamples.lean`); general formula `det_matrixD` (`FibonacciHessenberg.lean`).

### 2. Section 1, Equation (8) & Table 1 (`E_{n,t}`, lines 241–242 and 392–396)

- **Source statement:** `arXiv:2410.22915v1` states `|E_{n,t}| = F_{2n - 2} t + F_{2n - 1}` for `n ≥ 1` and lists `|E_{2,t}| = 2t + 3` (`1, 3, 5, 7` for `t = -1, 0, 1, 2`).
- **Discrepancy:** Since `E_{n,t}` replaces the `(1, 1)` entry `2` of `D_{n,t}` with `1` for `n ≥ 2` (while `E_{1,t} = (t + 1)`), at `n = 1` one has `det (E_{1,t}) = t + 1 ≠ F_0 t + F_1 = 1`, and for `n ≥ 2` the identity `det (E_{n,t}) = F_{2n - 2} t + F_{2n - 1}` gives `det (E_{2,t}) = F_2 t + F_3 = t + 2` (`1, 2, 3, 4` for `t = -1, 0, 1, 2`) rather than `2t + 3`.
- **Formalized counterexample & repair:** `errata_matrixE_one_ne_formula`, `errata_matrixE_two_ne`, `errata_matrixE_two_tab1` (`ErrataCounterexamples.lean`); sharp formulas `det_matrixE_one` and `det_matrixE` (`2 ≤ n`) in `FibonacciHessenberg.lean`.

### 3. Section 1, Equation (10) & Table 1 (`G_{n,t}`, lines 266–267 and 416–420)

- **Source statement:** `arXiv:2410.22915v1` lists `|G_{2,t}| = 2t + 1` (`-1, 1, 3, 5` for `t = -1, 0, 1, 2`) and `|G_{3,t}| = 3t + 2` (`-1, 2, 5, 8` for `t = -1, 0, 1, 2`), alongside `|G_{n,t}| = F_{n - 2} + t F_{n - 1}` for `n ≥ 1`.
- **Discrepancy:** For `n ≥ 2`, `det (G_{n,t}) = F_{n - 2} + t F_{n - 1}` holds, which gives `det (G_{2,t}) = F_0 + t F_1 = t` and `det (G_{3,t}) = F_1 + t F_2 = t + 1` (while `det (G_{1,t}) = t + 1`).
- **Formalized counterexample & repair:** `errata_matrixG_two_ne`, `errata_matrixG_three_ne` (`ErrataCounterexamples.lean`); sharp formulas `det_matrixG_one` and `det_matrixG` (`2 ≤ n`) in `FibonacciHessenberg.lean`.

### 4. Section 1, Equation (11) & Table 1 (`H_{n,t}`, lines 278–279 and 428–432)

- **Source statement:** `arXiv:2410.22915v1` lists `|H_{2,t}| = 2t + 3` (`1, 3, 5, 7` for `t = -1, 0, 1, 2`) and `|H_{3,t}| = 5t + 8` (`3, 8, 13, 18` for `t = -1, 0, 1, 2`), alongside `|H_{n,t}| = F_{2n - 1} + t F_{2n - 2}` for `n ≥ 1`.
- **Discrepancy:** For `n ≥ 2`, `det (H_{n,t}) = F_{2n - 1} + t F_{2n - 2}` holds, which gives `det (H_{2,t}) = F_3 + t F_2 = t + 2` and `det (H_{3,t}) = F_5 + t F_4 = 3t + 5` (while `det (H_{1,t}) = t + 1`).
- **Formalized counterexample & repair:** `errata_matrixH_two_ne`, `errata_matrixH_three_ne` (`ErrataCounterexamples.lean`); sharp formulas `det_matrixH_one` and `det_matrixH` (`2 ≤ n`) in `FibonacciHessenberg.lean`.

### 5. Section 1 & Table 2 (`C^i_{n,t}`, `D^i_{n,t}`, `E^i_{n,t}`, lines 450–464)

- **Source statement:** Section 1 describes forming `C^i_{n,t}, D^i_{n,t}, E^i_{n,t}` "by substituting the `i^{th}` column by column `1`", states `|E^i_{n,t}| = t F_{n - i} + F_{n - i + 1}` for `n ≥ i ≥ 2` (and Table 2 lists `t F_{n - 1} + F_n`, `t F_{n - 2} + F_{n - 1}`, `t F_{n - 3} + F_{n - 2}` for `i = 1, 2, 3`), and writes `2 |E_{n,t}| = (t + 1) + ∑_{i=1}^n |E^i_{n,t}|` for `n ≥ 2` (as well as `|C_{n,t}^i| = t + ∑_{i=1}^n |C_{n,t}^i|`).
- **Discrepancy:**
  1. Literally replacing column `i` (`i ≥ 2`) by column `1` produces two identical columns and hence determinant `0`; the formulas for `C^i_{n,t}` and `D^i_{n,t}` hold when replacing column `i` by the all-ones column `(1, …, 1)^T`.
  2. For `E_{n,t}` (`2 ≤ n`), column `1` is already `(1, …, 1)^T`. Hence replacing column `1` (`0`-indexed `0`) by `(1, …, 1)^T` leaves `E_{n,t}` unchanged (`det (E^0_{n,t}) = F_{2n - 2} t + F_{2n - 1}`), while replacing column `i` (`i ≥ 2`) by `(1, …, 1)^T` duplicates column `1` and yields `det = 0`. Consequently, `(t + 1) + ∑_{i=1}^n det (E^i_{n,t}) = (t + 1) + det (E_{n,t})` rather than `2 det (E_{n,t})`.
- **Formalized counterexample & repair:** `errata_colReplaceCol0_matrixC_ne`, `errata_colReplaceOnes_matrixE_zero_ne`, `errata_colReplaceOnes_matrixE_one_ne`, `errata_sum_colReplaceOnes_matrixE_ne` (`ErrataCounterexamples.lean`); sharp theorems `det_colReplaceOnes_matrixC`, `sum_det_colReplaceOnes_matrixC`, `det_colReplaceOnes_matrixD`, `sum_det_colReplaceOnes_matrixD`, `det_colReplaceOnes_matrixE_zero`, `det_colReplaceOnes_matrixE_of_ne_zero`, and `sum_det_colReplaceOnes_matrixE` (`ColumnReplacedAndLorentzProducts.lean`).

### 6. Section 1, Theorem 2 (`n = 0` boundary, line 521)

- **Source statement:** Theorem 2 states `det (A ·_L B) = -det A · det B` for every `A, B ∈ L_n^n`.
- **Discrepancy:** For `n ≥ 1`, `det (I_n^n) = -1` and the identity holds; for `0 × 0` matrices (`n = 0`), `det (I_0^0) = 1`, so `det (I_0 ⬝_L I_0) = 1 ≠ -1 = -(det I_0 · det I_0)`.
- **Formalized counterexample & repair:** `errata_det_lorentzMul_zero` (`ErrataCounterexamples.lean`); sharp theorem `det_lorentzMul` (`1 ≤ n`) in `HessenbergLorentz.lean`.

### 7. Section 2, Conclusions 2–3 & Table 3 (`EF_{n,t}`, `GH_{n,t}`, lines 621, 643–647, 699–734, 766, 771–809)

- **Source statement:**
  1. Conclusion 2 and Table 3 list `det (EF_{2,t}) = -4t^2 - 8t - 3` (`1, -3, -15, -35` for `t = -1, 0, 1, 2`) and `det (EF_{3,t}) = -15t^2 - 34t - 16` (`3, -16, -65, -144`), and Table 3 lists `-2` for `|EF_{1,1}|`.
  2. Conclusion 3 displays `-4t^2 - 8t - 3` at `n = 2`, `-15t^2 - 34t - 16` at `n = 3`, and the general `EF_{n,t}` polynomial `-F_{2n - 2} F_{n + 1} t^2 - (F_{2n - 2} F_n + F_{n + 1} F_{2n - 1}) t - F_{2n - 1} F_n` in both its statement (line 699) and final sequence display (line 766), and Table 3 lists `-2` at `n = 1, t = 1` as well as the `CD_{n,t}` entries at `n = 2, 3`.
- **Discrepancy:**
  1. For `n ≥ 2`, `det (EF_{n,t}) = -F_{2n - 2} F_{n + 1} t^2 - (F_{2n - 2} F_n + F_{n + 1} F_{2n - 1}) t - F_{2n - 1} F_n` gives `det (EF_{2,t}) = -(t + 2)(2t + 1) = -2t^2 - 5t - 2` (`1, -2, -9, -20` for `t = -1, 0, 1, 2`) and `det (EF_{3,t}) = -(3t + 5)(3t + 2) = -9t^2 - 21t - 10` (`2, -10, -40, -88`), while at `n = 1, t = 1`, `det (EF_{1,1}) = -(1 + 1)^2 = -4`.
  2. For `n ≥ 2`, `det (GH_{n,t}) = -F_{n - 1} F_{2n - 2} t^2 - (F_{n - 2} F_{2n - 2} + F_{n - 1} F_{2n - 1}) t - F_{n - 2} F_{2n - 1}` (derived on line 760) gives `det (GH_{2,t}) = -t(t + 2) = -t^2 - 2t` (`1, 0, -3, -8` for `t = -1, 0, 1, 2`) and `det (GH_{3,t}) = -(t + 1)(3t + 5) = -3t^2 - 8t - 5` (`0, -5, -16, -33`), while at `n = 1, t = 1`, `det (GH_{1,1}) = -4`.
- **Formalized counterexample & repair:** `errata_det_matrixEF_two_ne`, `errata_det_matrixEF_one_tab3_ne`, `errata_det_matrixGH_two_ne`, `errata_det_matrixGH_three_ne`, `errata_det_matrixGH_general_copy_paste_ne`, `errata_det_matrixGH_one_tab3_ne` (`ErrataCounterexamples.lean`); sharp theorems `det_matrixEF_one`, `det_matrixEF`, `det_matrixGH_one`, `det_matrixGH`, and Table 3 specializations (`ColumnReplacedAndLorentzProducts.lean`).

## Source & Attribution

- **Title**: *Investigation of Determinants of Fibonacci-Hessenberg-Lorentz Matrices and Special Number Sequences*
- **Author(s)**: Ibrahim Gokcan, Ali Hikmet Deger
- **Copyright**: Copyright © 2024 Ibrahim Gokcan, Ali Hikmet Deger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22915 (`arXiv:2410.22915v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, matrix families, determinant recurrences, column-replacement identities, Lorentz matrix products, and specialization tables from Sections 1–2 of `arXiv:2410.22915v1` (`sn-article.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over arbitrary commutative rings `R` (specializing to `ℤ` and `ℂ`).

All declarations live in `namespace Papers.arxiv_2410_22915` and are exported through [`Papers/arxiv_2410_22915.lean`](Papers/arxiv_2410_22915/).

## Module Correspondence

| Source Section (`arXiv:2410.22915v1`) | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 1: Hessenberg & Tridiagonal Determinants (Eqs. (1)–(5)) | [`HessenbergLorentz.lean`](Papers/arxiv_2410_22915/HessenbergLorentz.lean) | `IsLowerHessenberg`, `det_succ_eq_add_of_isLowerHessenberg`, `isLowerHessenberg_of_isTridiagonal`, `matrixA`, `det_matrixA`, `matrixB`, `det_matrixB` |
| Section 1: Lorentz Inner Product & Multiplication (Eqs. (13)–(16), Defs. 4–7, Thms. 1–2) | [`HessenbergLorentz.lean`](Papers/arxiv_2410_22915/HessenbergLorentz.lean) | `lorentzSign`, `lorentzInner`, `lorentzMetric`, `lorentzMul`, `lorentzMul_assoc`, `lorentzMul_add`, `add_lorentzMul`, `smul_lorentzMul`, `lorentzMul_smul`, `IsLorentzInvertible`, `IsLorentzOrthogonal`, `det_lorentzMul` (`1 ≤ n`) |
| Section 1: Fibonacci-Hessenberg Families (Defs. 1–2, Eqs. (6)–(12), Table 1) | [`FibonacciHessenberg.lean`](Papers/arxiv_2410_22915/FibonacciHessenberg.lean) | `firstTypeFib`, `secondTypeFib`, `IsTypeFibonacci`, `IsFibonacciHessenberg`, `lucasSeq`, `matrixC`–`matrixK`, `signDiagMatrix` conjugation symmetries, `det_matrixC`–`det_matrixK`, `isFibonacciHessenberg_matrixC`–`isFibonacciHessenberg_matrixK`, Table 1 specializations (`t = -1, 0, 1, 2`) |
| Section 1: Column-Replaced Matrices (Table 2) | [`ColumnReplacedAndLorentzProducts.lean`](Papers/arxiv_2410_22915/ColumnReplacedAndLorentzProducts.lean) | `colReplaceCol0`, `colReplaceOnes`, `det_colReplaceOnes_matrixC`, `sum_det_colReplaceOnes_matrixC`, `det_colReplaceOnes_matrixD`, `sum_det_colReplaceOnes_matrixD`, `det_colReplaceOnes_matrixE_zero`, `det_colReplaceOnes_matrixE_of_ne_zero`, `sum_det_colReplaceOnes_matrixE` |
| Section 2: Fibonacci-Hessenberg-Lorentz Products (Conclusions 1–3, Table 3) | [`ColumnReplacedAndLorentzProducts.lean`](Papers/arxiv_2410_22915/ColumnReplacedAndLorentzProducts.lean) | `matrixCD`, `det_matrixCD`, `matrixEF`, `det_matrixEF_one`, `det_matrixEF`, `matrixGH`, `det_matrixGH_one`, `det_matrixGH`, Table 3 specializations (`t = -1, 0, 1, 2`) |
| Sections 1–2: Small-`n` & Table Discrepancies | [`ErrataCounterexamples.lean`](Papers/arxiv_2410_22915/ErrataCounterexamples.lean) | Compiling counterexamples on `Matrix (Fin n) (Fin n) ℤ` for all statement and table discrepancies documented in `## Formalization Notes` |
