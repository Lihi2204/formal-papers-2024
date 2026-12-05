module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Gokcan, Ali Hikmet Deger,
   "Investigation of Determinants of Fibonacci-Hessenberg-Lorentz Matrices and Special Number
   Sequences", arXiv:2410.22915 (v1), https://arxiv.org/abs/2410.22915v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22915.ColumnReplacedAndLorentzProducts

/-!
# Counterexamples for Statement and Table Discrepancies in `arXiv:2410.22915v1`

This module provides compiling Lean disproofs on genuine matrix carriers
(`Matrix (Fin n) (Fin n) ℤ`) for every literal statement and table discrepancy identified in
Gokcan and Deger (`arXiv:2410.22915v1`, `sn-article.tex`):

1. **Section 1, Equation (7) & Table 1 (`D_{3,t}`):** at `n = 3`, `det (D_{3,t}) = 5t + 8` rather
   than `3t + 5` (giving `3, 8, 13, 18` rather than `2, 5, 8, 11` for `t = -1, 0, 1, 2`).
2. **Section 1, Equation (8) & Table 1 (`E_{n,t}`):** at `n = 1`, `det (E_{1,t}) = t + 1 ≠ 1`; at
   `n = 2`, `det (E_{2,t}) = t + 2` rather than `2t + 3` (`1, 2, 3, 4` rather than `1, 3, 5, 7`).
3. **Section 1, Equation (10) & Table 1 (`G_{n,t}`):** at `n = 2`, `det (G_{2,t}) = t` rather
   than `2t + 1`; at `n = 3`, `det (G_{3,t}) = t + 1` rather than `3t + 2`.
4. **Section 1, Equation (11) & Table 1 (`H_{n,t}`):** at `n = 2`, `det (H_{2,t}) = t + 2` rather
   than `2t + 3`; at `n = 3`, `det (H_{3,t}) = 3t + 5` rather than `5t + 8`.
5. **Section 1 & Table 2 (`C^i_{n,t}`, `E^i_{n,t}`):** literal replacement of column `i` by
   column `1` (`colReplaceCol0`) has determinant `0` for `i ≠ 0`; for `E^i_{n,t}` with all-ones
   replacement (`colReplaceOnes`), `det (E^0_{3,1}) = 8 ≠ 3`, `det (E^1_{3,1}) = 0 ≠ 2`, and
   `2 det (E_{3,1}) = 16 ≠ (1 + 1) + ∑_i det (E^i_{3,1}) = 11`.
6. **Section 1, Theorem 2 (`n = 0` boundary):** at `n = 0`, `det (I_0 ⬝_L I_0) = 1 ≠ -1`.
7. **Section 2, Conclusions 2–3 & Table 3 (`EF_{n,t}`, `GH_{n,t}`):** at `n = 2, t = 1`,
   `det (EF_{2,1}) = -9 ≠ -15` and `det (GH_{2,1}) = -3 ≠ -15`; at `n = 3, t = 1`,
   `det (GH_{3,1}) = -16 ≠ -65`; at `n = 1, t = 1`, `det (EF_{1,1}) = det (GH_{1,1}) = -4 ≠ -2`.

## Main declarations

* `errata_matrixD_three_ne`, `errata_matrixD_three_tab1`
* `errata_matrixE_one_ne_formula`, `errata_matrixE_two_ne`, `errata_matrixE_two_tab1`
* `errata_matrixG_two_ne`, `errata_matrixG_three_ne`
* `errata_matrixH_two_ne`, `errata_matrixH_three_ne`
* `errata_colReplaceCol0_matrixC_ne`, `errata_colReplaceOnes_matrixE_zero_ne`,
  `errata_colReplaceOnes_matrixE_one_ne`, `errata_sum_colReplaceOnes_matrixE_ne`
* `errata_det_lorentzMul_zero`
* `errata_det_matrixEF_two_ne`, `errata_det_matrixEF_one_tab3_ne`,
  `errata_det_matrixGH_two_ne`, `errata_det_matrixGH_three_ne`,
  `errata_det_matrixGH_general_copy_paste_ne`, `errata_det_matrixGH_one_tab3_ne`

## Source correspondence

* `sn-article.tex` (`arXiv:2410.22915v1`), Sections 1–2 and
  Tables 1–3; detailed analysis in `README.md#formalization-notes`.

## Formalization Notes

* Every theorem in this file witnesses a concrete discrepancy between the literal formula or table
  entry in `arXiv:2410.22915v1` and the exact determinant on `Matrix (Fin n) (Fin n) ℤ`.
-/

@[expose] public section

namespace Papers.arxiv_2410_22915

open Finset
open scoped Matrix

/-! ### 1. Section 1 and Table 1 Discrepancies (`D_{n,t}`, `E_{n,t}`, `G_{n,t}`, `H_{n,t}`) -/

section SectionOneErrata

/-- **Section 1, Equation (7) & Table 1 (`D_{3,t}`, lines 229 & 384):**
`arXiv:2410.22915v1` writes `|D_{3,t}| = 3t + 5`; at `t = 1`, `det (D_{3,1}) = 13 ≠ 8`. -/
theorem errata_matrixD_three_ne :
    (matrixD (R := ℤ) 3 1).det ≠ 3 * 1 + 5 := by
  rw [det_matrixD (by omega)]
  decide

/-- **Section 1, Equation (7) & Table 1 (`D_{3,t}`, lines 230 & 380–383):**
For `t = -1, 0, 1, 2`, `det (D_{3,t})` equals `(3, 8, 13, 18)` rather than `(2, 5, 8, 11)`. -/
theorem errata_matrixD_three_tab1 :
    (matrixD (R := ℤ) 3 (-1)).det = 3 ∧ (matrixD (R := ℤ) 3 0).det = 8 ∧
      (matrixD (R := ℤ) 3 1).det = 13 ∧ (matrixD (R := ℤ) 3 2).det = 18 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [det_matrixD (by omega)]
    decide

/-- **Section 1, Equation (8) & Table 1 (`E_{1,t}`, lines 241 & 396):**
The general formula `F_{2n - 2} * t + F_{2n - 1}` evaluates to `1` at `n = 1`, whereas
`det (E_{1,t}) = t + 1` (`2 ≠ 1` at `t = 1`). -/
theorem errata_matrixE_one_ne_formula :
    (matrixE (R := ℤ) 1 1).det ≠
      (Nat.fib (2 * 1 - 2) : ℤ) * 1 + (Nat.fib (2 * 1 - 1) : ℤ) := by
  rw [det_matrixE_one]
  decide

/-- **Section 1, Equation (8) & Table 1 (`E_{2,t}`, lines 241 & 396):**
`arXiv:2410.22915v1` writes `|E_{2,t}| = 2t + 3`; at `t = 1`, `det (E_{2,1}) = 3 ≠ 5`. -/
theorem errata_matrixE_two_ne :
    (matrixE (R := ℤ) 2 1).det ≠ 2 * 1 + 3 := by
  rw [det_matrixE (by omega)]
  decide

/-- **Section 1, Equation (8) & Table 1 (`E_{2,t}`, lines 242 & 392–395):**
For `t = -1, 0, 1, 2`, `det (E_{2,t})` equals `(1, 2, 3, 4)` rather than `(1, 3, 5, 7)`. -/
theorem errata_matrixE_two_tab1 :
    (matrixE (R := ℤ) 2 (-1)).det = 1 ∧ (matrixE (R := ℤ) 2 0).det = 2 ∧
      (matrixE (R := ℤ) 2 1).det = 3 ∧ (matrixE (R := ℤ) 2 2).det = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [det_matrixE (by omega)]
    decide

/-- **Section 1, Equation (10) & Table 1 (`G_{2,t}`, lines 266 & 420):**
`arXiv:2410.22915v1` writes `|G_{2,t}| = 2t + 1`; at `t = 1`, `det (G_{2,1}) = 1 ≠ 3`. -/
theorem errata_matrixG_two_ne :
    (matrixG (R := ℤ) 2 1).det ≠ 2 * 1 + 1 := by
  rw [det_matrixG (by omega)]
  decide

/-- **Section 1, Equation (10) & Table 1 (`G_{3,t}`, lines 266 & 420):**
`arXiv:2410.22915v1` writes `|G_{3,t}| = 3t + 2`; at `t = 1`, `det (G_{3,1}) = 2 ≠ 5`. -/
theorem errata_matrixG_three_ne :
    (matrixG (R := ℤ) 3 1).det ≠ 3 * 1 + 2 := by
  rw [det_matrixG (by omega)]
  decide

/-- **Section 1, Equation (11) & Table 1 (`H_{2,t}`, lines 278 & 432):**
`arXiv:2410.22915v1` writes `|H_{2,t}| = 2t + 3`; at `t = 1`, `det (H_{2,1}) = 3 ≠ 5`. -/
theorem errata_matrixH_two_ne :
    (matrixH (R := ℤ) 2 1).det ≠ 2 * 1 + 3 := by
  rw [det_matrixH (by omega)]
  decide

/-- **Section 1, Equation (11) & Table 1 (`H_{3,t}`, lines 278 & 432):**
`arXiv:2410.22915v1` writes `|H_{3,t}| = 5t + 8`; at `t = 1`, `det (H_{3,1}) = 8 ≠ 13`. -/
theorem errata_matrixH_three_ne :
    (matrixH (R := ℤ) 3 1).det ≠ 5 * 1 + 8 := by
  rw [det_matrixH (by omega)]
  decide

end SectionOneErrata

/-! ### 2. Column-Replaced Matrix Discrepancies (Section 1 & Table 2) -/

section ColumnReplacedErrata

/-- **Section 1, Column-Replaced Matrices (line 450):**
Literally substituting column `i` (`1`-indexed `i = 2`, `0`-indexed `1`) by column `1` (`0`-indexed
`0`) yields a singular matrix (`det = 0`), whereas Table 2 (`t * F_{n - 2} + F_{n - 3}`)
corresponds to substituting column `i` by the all-ones column `(1, ..., 1)^T`. -/
theorem errata_colReplaceCol0_matrixC_ne :
    (colReplaceCol0 (matrixC (R := ℤ) 3 1) 1).det ≠
      1 * (Nat.fib (3 - 2) : ℤ) + (Nat.fib (3 - 3) : ℤ) := by
  rw [det_colReplaceCol0_of_ne_zero _ (by decide)]
  decide

/-- **Section 1 & Table 2 (`E^1_{n,t}`, lines 450 & 459):**
`arXiv:2410.22915v1` lists `|E^1_{n,t}| = t * F_{n - 1} + F_n`; at `n = 3, t = 1`,
`det (E^0_{3,1}) = 8 ≠ 1 * F_2 + F_3 = 3`. -/
theorem errata_colReplaceOnes_matrixE_zero_ne :
    (colReplaceOnes (matrixE (R := ℤ) 3 1) ⟨0, by omega⟩).det ≠
      1 * (Nat.fib (3 - 1) : ℤ) + (Nat.fib 3 : ℤ) := by
  rw [det_colReplaceOnes_matrixE_zero (by omega)]
  decide

/-- **Section 1 & Table 2 (`E^2_{n,t}`, lines 450 & 460):**
`arXiv:2410.22915v1` lists `|E^i_{n,t}| = t * F_{n - i} + F_{n - i + 1}` for `n ≥ i ≥ 2`; at
`n = 3, i = 2` (`0`-indexed `1`), `t = 1`, `det (E^1_{3,1}) = 0 ≠ 1 * F_1 + F_2 = 2`. -/
theorem errata_colReplaceOnes_matrixE_one_ne :
    (colReplaceOnes (matrixE (R := ℤ) 3 1) ⟨1, by omega⟩).det ≠
      1 * (Nat.fib (3 - 2) : ℤ) + (Nat.fib (3 - 2 + 1) : ℤ) := by
  rw [det_colReplaceOnes_matrixE_of_ne_zero (by omega) 1 (by decide)]
  decide

/-- **Section 1, Sum Identity for `E^i_{n,t}` (line 450):**
`arXiv:2410.22915v1` writes `2 |E_{n,t}| = (t + 1) + ∑_{i=1}^n |E^i_{n,t}|` for `n ≥ 2`; at
`n = 3, t = 1`, `2 det (E_{3,1}) = 16 ≠ (1 + 1) + ∑ i, det (E^i_{3,1}) = 11`. -/
theorem errata_sum_colReplaceOnes_matrixE_ne :
    2 * (matrixE (R := ℤ) 3 1).det ≠
      (1 + 1) + ∑ i : Fin 3, (colReplaceOnes (matrixE (R := ℤ) 3 1) i).det := by
  rw [sum_det_colReplaceOnes_matrixE (R := ℤ) (n := 3) (by omega) 1, det_matrixE (by omega)]
  decide

end ColumnReplacedErrata

/-! ### 3. Section 1 Theorem 2 Boundary (`n = 0`) and Section 2 / Table 3 Discrepancies -/

section SectionTwoErrata

/-- **Section 1, Theorem 2 (`n = 0` boundary, line 521):**
For `0 × 0` matrices (`L_0^0`), `det (I_0 ⬝_L I_0) = det (I_0) = 1 ≠ -1 = -(det I_0 * det I_0)`,
so Theorem 2 requires `1 ≤ n`. -/
theorem errata_det_lorentzMul_zero :
    (lorentzMul (1 : Matrix (Fin 0) (Fin 0) ℤ) 1).det ≠
      -((1 : Matrix (Fin 0) (Fin 0) ℤ).det * (1 : Matrix (Fin 0) (Fin 0) ℤ).det) := by
  simp

/-- **Section 2, Conclusion 2 & Table 3 (`EF_{2,t}`, lines 621, 647 & 792):**
`arXiv:2410.22915v1` writes `det (EF_{2,t}) = -4t^2 - 8t - 3` (and `-15` at `t = 1`); in fact
`det (EF_{2,1}) = -(1 + 2) * (2 * 1 + 1) = -9 ≠ -15`. -/
theorem errata_det_matrixEF_two_ne :
    (matrixEF (R := ℤ) 2 1).det ≠ -4 * 1 ^ 2 - 8 * 1 - 3 := by
  rw [det_matrixEF (by omega)]
  decide

/-- **Section 2, Table 3 (`EF_{1,1}`, line 792):**
Table 3 lists `-2` at `n = 1, t = 1` for `|EF_{n,t}|`, whereas `det (EF_{1,1}) = -(1 + 1)^2 = -4`.
-/
theorem errata_det_matrixEF_one_tab3_ne :
    (matrixEF (R := ℤ) 1 1).det ≠ -2 := by
  rw [det_matrixEF_one]
  decide

/-- **Section 2, Conclusion 3 & Table 3 (`GH_{2,t}`, lines 699, 718 & 804):**
`arXiv:2410.22915v1` writes `det (GH_{2,t}) = -4t^2 - 8t - 3` (and `-15` at `t = 1`); in fact
`det (GH_{2,1}) = -1 * (1 + 2) = -3 ≠ -15`. -/
theorem errata_det_matrixGH_two_ne :
    (matrixGH (R := ℤ) 2 1).det ≠ -4 * 1 ^ 2 - 8 * 1 - 3 := by
  rw [det_matrixGH (by omega)]
  decide

/-- **Section 2, Conclusion 3 & Table 3 (`GH_{3,t}`, lines 699, 732 & 804):**
`arXiv:2410.22915v1` writes `det (GH_{3,t}) = -15t^2 - 34t - 16` (and `-65` at `t = 1`); in fact
`det (GH_{3,1}) = -(1 + 1) * (3 * 1 + 5) = -16 ≠ -65`. -/
theorem errata_det_matrixGH_three_ne :
    (matrixGH (R := ℤ) 3 1).det ≠ -15 * 1 ^ 2 - 34 * 1 - 16 := by
  rw [det_matrixGH (by omega)]
  decide

/-- **Section 2, Conclusion 3 General Formula Display (lines 699 & 766):**
Both the statement and final display of Conclusion 3 copy-paste the `EF_{n,t}` polynomial
`-F_{2n-2} F_{n+1} t^2 - (F_{2n-2} F_n + F_{n+1} F_{2n-1}) t - F_{2n-1} F_n` instead of the
`GH_{n,t}` formula
`-F_{n-1} F_{2n-2} t^2 - (F_{n-2} F_{2n-2} + F_{n-1} F_{2n-1}) t - F_{n-2} F_{2n-1}`
derived at line 760; at `n = 2, t = 1`, `det (GH_{2,1}) = -3 ≠ -9`. -/
theorem errata_det_matrixGH_general_copy_paste_ne :
    (matrixGH (R := ℤ) 2 1).det ≠
      -((Nat.fib (2 * 2 - 2) : ℤ) * (Nat.fib (2 + 1) : ℤ)) * 1 ^ 2 -
        ((Nat.fib (2 * 2 - 2) : ℤ) * (Nat.fib 2 : ℤ) +
          (Nat.fib (2 + 1) : ℤ) * (Nat.fib (2 * 2 - 1) : ℤ)) * 1 -
        (Nat.fib (2 * 2 - 1) : ℤ) * (Nat.fib 2 : ℤ) := by
  rw [det_matrixGH (by omega)]
  decide

/-- **Section 2, Table 3 (`GH_{1,1}`, line 804):**
Table 3 lists `-2` at `n = 1, t = 1` for `|GH_{n,t}|`, whereas `det (GH_{1,1}) = -(1 + 1)^2 = -4`.
-/
theorem errata_det_matrixGH_one_tab3_ne :
    (matrixGH (R := ℤ) 1 1).det ≠ -2 := by
  rw [det_matrixGH_one]
  decide

end SectionTwoErrata

end Papers.arxiv_2410_22915
