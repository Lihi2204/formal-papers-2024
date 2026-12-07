# Formalization of *Explicit solution of system of two higher-order recurrences* (`arXiv:2408.12196`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

> László Németh and László Szalay, *"Explicit solution of system of two higher-order recurrences"*,
> `arXiv:2408.12196v1` (2024-08-22), `Recu_2xn_sys_arxiv.tex`.

## Formalization Notes

Formalization notes for László Németh and László Szalay, *"Explicit solution of system of two
higher-order recurrences"* (`arXiv:2408.12196v1`, 2024-08-22; compiled source
`Recu_2xn_sys_arxiv.tex`).

### 1. Remark 1 explicit coefficient vector (`Recu_2xn_sys_arxiv.tex`, lines 527–560)

- **Source location**: Section 1, Remark 1 (lines 527–560), displaying the explicit formula for
  `c^{(s)}` (printed as `c^{(k)}` on line 529).
- **Statement discrepancies**:
  1. **Row `2s - 6` (line 551)**: the printed entry reads
     `-|\mathbf{A}_{s-2}| -\Det{\mathbf{A}^{(s-4,s-2)}} - \Det{\mathbf{A}^{(s-5,s-1)}} -\Det{\mathbf{A}^{(s-6,s)}}`,
     repeating `-|\mathbf{A}_{s-2}|` from row `2s - 4` (line 553) instead of
     `-|\mathbf{A}_{s-3}|`.
  2. **Middle rows `s - 2`, `s - 1`, and `s` (lines 542–544)**: the displayed entries tacitly
     assume `s` is even (printing `-|\mathbf{A}_{\lfloor s/2 \rfloor}|` and
     `\Det{\mathbf{A}^{(-1+s/2, 1+s/2)}}` in row `s`, and `-|\mathbf{A}_{\lfloor (s-1)/2 \rfloor}|`
     in row `s - 2`). When `s` is odd, `-|\mathbf{A}_m|` terms appear only at even indices `2m`,
     not in row `s` or row `s - 2` (and `s/2` is not an integer).
- **Lean counterexamples** (`Papers/arxiv_2408_12196/MainTheorem.lean`):
  - `LinearRecurrence.remark1_row_two_mul_sub_six_counterexample`: exhibits `A : Fin 7 → Matrix (Fin 2) (Fin 2) ℂ`
    (`A 4 = 1`, `0` elsewhere) where the true `(2s - 6)`-th entry `c_8^{(7)}` equals `0`, whereas
    the printed expression beginning with `-|\mathbf{A}_{s-2}|` evaluates to `-1`.
  - `LinearRecurrence.remark1_odd_order_middle_row_counterexample`: exhibits `A : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ`
    (`A 1 = 1`, `0` elsewhere) where the true `s`-th entry `c_5^{(5)}` equals `0`, whereas
    including `-|\mathbf{A}_{\lfloor 5/2 \rfloor}| = -|\mathbf{A}_2|` evaluates to `-1`.
- **Formalized statement**: `LinearRecurrence.coupledRecCoeffsClosed` (`Defs.lean`) and
  `LinearRecurrence.IsCoupledRecurrence.eq_sum_coupledRecCoeffsClosed` (`MainTheorem.lean`) give
  the exact parity-independent closed form valid for all `s ≥ 1` and all commutative rings `R`.

### 2. Section 3.1 initial value `b_{1,k}` and Remark 2 OEIS labels (`Recu_2xn_sys_arxiv.tex`, lines 580, 711)

- **Source location**: Section 3.1 (line 580) and Remark 2 (line 711).
- **Statement discrepancies**:
  1. **Line 580**: after stating `a_{1,k} = 1`, `b_{1,k} = 1`, the text prints
     `Assume that we let a_{0,k}=1 and b_{1,k}=0 for any k`, a typographical slip for
     `b_{0,k} = 0` (matching line 628, which correctly sets `b_{0,k} = 0` and `b_{1,k} = 1`).
  2. **Line 711 (Remark 2)**: states that `(a_{n,0})`, `(a_{n,1})`, `(a_{n,2})` appear in OEIS as
     A000004 (`0, 0, 0, ...`), A001477 (`0, 1, 2, ...`), and A023610 (`0, 1, 3, 7, ...`),
     whereas those sequences are `(b_{n,0})`, `(b_{n,1})`, `(b_{n,2})` (`a_{n,1} = 1` matches
     A000012 and `a_{n,2} = F_{n+1}` matches A000045).
- **Lean counterexamples** (`Papers/arxiv_2408_12196/DominoTilings.lean`):
  - `Finpartition.not_bwTilingWhite_one_eq_zero`: proves `bwTilingWhite 1 k ≠ 0` (`= 1`) for all
    `1 ≤ k`, while `Finpartition.bwTilingWhite_zero` gives `bwTilingWhite 0 k = 0`.
  - `Finpartition.bwTilingBlack_zero_zero_ne_zero`, `Finpartition.bwTilingBlack_two_one_ne_two`, and
    `Finpartition.bwTilingBlack_two_two_ne_three`: prove `a_{0,0} = 1 ≠ 0`, `a_{2,1} = 1 ≠ 2`,
    and `a_{2,2} = 2 ≠ 3`.
- **Amended statements**: `Finpartition.bwTilingWhite_zero` (`b_{0,k} = 0`) and
  `Finpartition.bwTilingWhite_zero_right`, `Finpartition.bwTilingWhite_one_right`, and
  `Finpartition.bwTilingWhite_two_eq_fib_conv` (`DominoTilings.lean` and `TilingExamples.lean`),
  identifying `(b_{n,0})`, `(b_{n,1})`, `(b_{n,2})` with A000004, A001477, and A023610.

### 3. Section 3.1 `k = 3` recurrence subscript (`Recu_2xn_sys_arxiv.tex`, line 624)

- **Source location**: Section 3.1 (line 624).
- **Note**: prints the `k = 3` separated recurrence with subscript `2`
  (`z_{n,2} = 2 z_{n-1,2} + z_{n-2,2} - 3 z_{n-4,2} - 2 z_{n-5,2} - z_{n-6,2}`) instead of
  `z_{n,3}, \dots, z_{n-6,3}` (note that `t_{n,2}` satisfies the order-`4` recurrence on line 623,
  and `t_{n,3}` does not satisfy the `k = 2` recurrence).
- **Lean counterexample & amended statement** (`Papers/arxiv_2408_12196/TilingExamples.lean`):
  - `Finpartition.bwTilingTotal_six_two_ne_k3_rec`: provides a counterexample to the literal printed equation at
    `n = 6` for `t_{n,2}` (`71 ≠ 76`); similarly `Finpartition.bwTilingTotal_six_three_ne_k2_rec`
    confirms `t_{6,3} = 118 ≠ 109` does not follow the `k = 2` recurrence.
  - `Finpartition.bwTiling_rec_k3`: proves the `k = 3` recurrence
    `z n = 2 * z (n - 1) + z (n - 2) - 3 * z (n - 4) - 2 * z (n - 5) - z (n - 6)` for `6 ≤ n`
    on `a_{n,3}`, `b_{n,3}`, and `t_{n,3}`.

## Source & Attribution

- **Title**: *Explicit solution of system of two higher-order recurrences*
- **Author(s)**: László Németh, László Szalay
- **Source**: https://arxiv.org/abs/2408.12196v1 (`arXiv:2408.12196v1`, 2024-08-22; `math.NT`, `math.CO`)
- **Copyright**: Copyright © 2024 László Németh and László Szalay (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties (Section 5 of CC BY 4.0).
- **Modifications & Non-Endorsement**: This Lean 4 formalization (`Papers/arxiv_2408_12196.lean`
  and `Papers/arxiv_2408_12196/*.lean`) and accompanying documentation (`README.md`)
  are an AI-generated formalization adapted from the source preprint; no endorsement by the
  original authors is implied.

## Scope

- **Complete compiled coverage**: Formalizes all mathematical results in Sections 1–3 of
  `Recu_2xn_sys_arxiv.tex` (general vector recurrences, coupled
  `2 × 2` systems, Theorem 1, repaired Remark 1, Section 3 square-and-domino tilings, Section 3.1
  black-and-white domino tilings, Table 1, and Remark 2).
- **Formalization notes**: Three minor statement/typographical discrepancies in Remark 1, Section 3.1, and
  Remark 2 are documented with compiling counterexamples and amended theorems in
  `## Formalization Notes`.

## Canonical Carriers Reused

- Scalar linear recurrences & solution spaces (`LinearRecurrence`, `LinearRecurrence.IsSolution`,
  `LinearRecurrence.ofMonic`, `LinearRecurrence.solSpace`): `Mathlib.Algebra.LinearRecurrence` and
  `PaperLib.Algebra.LinearRecurrence.Basic`
- Matrices, determinants, traces, and characteristic polynomials (`Matrix`, `Matrix.det`,
  `Matrix.trace`, `Matrix.charpoly`, `Matrix.aeval_self_charpoly`): `Mathlib.LinearAlgebra.Matrix.*`
- Typed linear metatile board tilings and untyped board partitions (`Finpartition.typedBoardWords`,
  `Finpartition.boardWords`, `Finpartition.boardTilings`, `Finpartition.boardTilingCount`):
  `PaperLib.Combinatorics.BoardTiling.Basic`, `Counting`, `Circular`
- Fibonacci numbers (`Nat.fib`): `Mathlib.Data.Nat.Fib.Basic`

All paper-specific declarations live inside `namespace Papers.arxiv_2408_12196` (organized under
`LinearRecurrence`, `Matrix`, and `Finpartition` sub-namespaces).

## Module Architecture & Source Correspondence

| Module | Source items (`Recu_2xn_sys_arxiv.tex`) | Main Lean declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2408_12196/Defs.lean) | Section 1 (`vecrec`, `eqsys:def`, `eq:z-K`, `eq:z`, `eqvect_recu`, Remark 1) | `LinearRecurrence.VectorRecurrence`, `LinearRecurrence.toLinearRecurrence`, `LinearRecurrence.IsCoupledRecurrence`, `LinearRecurrence.mkCoupledSeq`, `Matrix.crossCol`, `Matrix.crossDet`, `Matrix.det_sum_fin_two_lt`, `LinearRecurrence.coupledRecCoeffs`, `LinearRecurrence.coupledRecCoeffsClosed`, `LinearRecurrence.coupledRecCoeffs_eq_coupledRecCoeffsClosed` |
| [BlockCompanion.lean](Papers/arxiv_2408_12196/BlockCompanion.lean) | Section 2 (`eqsys:ext`, `eqsys:ext_vec`, `eq:pk_def`, `th:main`) | `LinearRecurrence.VectorRecurrence.companionMatrix`, `LinearRecurrence.coupledCompanionMatrix`, `LinearRecurrence.VectorRecurrence.initialState`, `LinearRecurrence.VectorRecurrence.charpoly_companionMatrix`, `LinearRecurrence.VectorRecurrence.IsSolution.isSolution_ofMonic_charpoly`, `LinearRecurrence.IsCoupledRecurrence.isSolution_ofMonic_charpoly` |
| [MainTheorem.lean](Papers/arxiv_2408_12196/MainTheorem.lean) | Sections 1–2 (`th:main`, `eq:pk_def`, `eq:z`, Remark 1) | `LinearRecurrence.det_polyRecMatrix_eq_charPoly_toLinearRecurrence`, `LinearRecurrence.IsCoupledRecurrence.eq_sum_coupledRecCoeffs`, `LinearRecurrence.IsCoupledRecurrence.eq_sum_coupledRecCoeffs_complex`, `LinearRecurrence.IsCoupledRecurrence.eq_sum_coupledRecCoeffsClosed`, `LinearRecurrence.remark1_row_two_mul_sub_six_counterexample`, `LinearRecurrence.remark1_odd_order_middle_row_counterexample`, `LinearRecurrence.nonCommComplex_main_witness` |
| [DominoTilings.lean](Papers/arxiv_2408_12196/DominoTilings.lean) | Section 3 (`eq:u`), Section 3.1 (`subsec:tiling`, `eqsys:example`, initial values, Remark 2) | `Finpartition.squareDominoTilings`, `Finpartition.squareDominoCount`, `Finpartition.DominoColor`, `Finpartition.IsNoBlackAfterWhite`, `Finpartition.bwDominoTilings`, `Finpartition.bwTilingBlack`, `Finpartition.bwTilingWhite`, `Finpartition.bwTilingTotal`, `Finpartition.bwTilingBlack_eq_sum`, `Finpartition.bwTilingWhite_eq_sum`, `Finpartition.kFib`, `Finpartition.bwTilingBlack_eq_kFib`, `Finpartition.not_bwTilingWhite_one_eq_zero` |
| [TilingExamples.lean](Papers/arxiv_2408_12196/TilingExamples.lean) | Section 3.1 (`eqvect_recu_example`, Table 1 `fig:Triangle_coef`, `k = 1..3`, Remark 2) | `Finpartition.bwStepMatrix`, `Finpartition.isCoupledRecurrence_bwTiling`, `Finpartition.coupledRecCoeffs_bwStepMatrix_eq`, `Finpartition.table_coef_row_1`..`7`, `Finpartition.bwTiling_isSolution`, `Finpartition.bwTiling_rec_k1`..`k3`, `Finpartition.bwTilingTotal_eq_sum_kFib`, `Finpartition.bwTilingTotal_two_eq_fib_conv`, `Finpartition.bwTilingTotal_three_vals`, `Finpartition.bwTilingTotal_four_vals`, `Finpartition.bwTilingTotal_six_two_ne_k3_rec` |

## Joint Non-Vacuity & Benchmark Witnesses

- **Non-commuting `2 × 2` complex witness (`s = 3`)**: `LinearRecurrence.nonCommComplexMats`
  constructs three non-commuting matrices in `Matrix (Fin 2) (Fin 2) ℂ` with nonzero imaginary and
  off-diagonal entries, and `LinearRecurrence.nonCommComplex_main_witness` verifies both
  `IsCoupledRecurrence` and the order-`6` scalar recurrence from
  `eq_sum_coupledRecCoeffs_complex` with nonzero values at `n = 6`.
- **Combinatorial tiling admissibility**: `Finpartition.exists_mem_bwDominoTilings` and
  `Finpartition.exists_not_isNoBlackAfterWhite_mem_typedBoardWords` witness nontrivial acceptance
  and rejection of `IsNoBlackAfterWhite`.
- **Coefficient triangle & OEIS checks**: `Finpartition.table_coef_row_1` through `table_coef_row_7`
  and `Finpartition.bwTilingTotal_zero_vals` through `bwTilingTotal_four_vals` verify the
  numerical tables in Section 3.1 and Remark 2.

## Verification Commands

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe axioms --module Papers.arxiv_2408_12196`
