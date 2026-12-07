# Sign Regularity Preserving Linear Operators (`arXiv:2408.02428`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Projesh Nath Choudhury and Shivangi Yadav**, *"Sign regularity preserving linear operators"*, `arXiv:2408.02428`, published in *Bulletin of the London Mathematical Society* (DOI: `10.1112/blms.70209`).

## Source & Attribution

- **Title**: *Sign regularity preserving linear operators*
- **Author(s)**: Projesh Nath Choudhury, Shivangi Yadav
- **Copyright**: Copyright © 2025 Projesh Nath Choudhury, Shivangi Yadav (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.02428 (`arXiv:2408.02428v3`); DOI: https://doi.org/10.1112/blms.70209; Bulletin of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Main Results & Source Correspondence

Every compiled definition, theorem, lemma, proposition, and remark in `SR-LPP-BLMS-R3.tex` (`arXiv:2408.02428`) is formalized faithfully under `namespace Papers.arxiv_2408_02428` (building on canonical shared carriers in `PaperLib.Analysis.SignRegularity.{Basic,Density,Order,OrderBounded}`):

| Paper Item (`SR-LPP-BLMS-R3.tex`) | Lean 4 Declaration(s) | Module |
| --- | --- | --- |
| Def. 1.1(1) Exchange matrix $P_n$ | `Matrix.exchangeMatrix` | `PaperLib.Analysis.SignRegularity.Basic` |
| Def. 1.1(2)–(4) $\mathcal{SR}$, $\mathcal{SSR}$, $\mathcal{SR}_k$, $\mathcal{SSR}_k$, $\mathcal{SR}_k(\epsilon)$, $\mathcal{SSR}_k(\epsilon)$ | `Matrix.IsSignRegular`, `Matrix.IsStrictlySignRegular`, `Matrix.IsSignRegularOfOrder`, `Matrix.IsStrictlySignRegularOfOrder`, `Matrix.IsSignRegularOfOrderWith`, `Matrix.IsStrictlySignRegularOfOrderWith` | `PaperLib.Analysis.SignRegularity.{Basic,Order,OrderBounded}` |
| Def. 1.1(5) $P(S)$ | `preserverSet`, `mem_preserverSet_iff` | `Papers.arxiv_2408_02428.SignRegularPreservers` |
| **Theorem A** (`\label{D}`, $m,n \ge 2$, $\max\{m,n\} \ge 3$) & **Remark 2.16** | `theorem_A_tfae`, `theorem_A_strict_tfae`, `preserves_isSignRegular_iff`, `preserves_isSignRegularOfOrder_iff`, `preserves_isStrictlySignRegular_iff`, `preserves_isStrictlySignRegularOfOrder_iff` | `Papers.arxiv_2408_02428.SignRegularPreservers` |
| Square redundancy of $A \mapsto A P_n$ (L144) | `srPreserverGenSquare`, `isCompOf_srPreserverGen_iff_square`, `theorem_A_square_tfae`, `theorem_A_square_strict_tfae` | `PreserverGenerators`, `SignRegularPreservers` |
| **Remark 1.2** ($m \neq n$, $\min\{m,n\} = 1$) | `sr1PreserverGenMinOne`, `preserves_isSignRegular_of_min_eq_one_tfae` | `Papers.arxiv_2408_02428.LowDimPreservers` |
| **Theorem B** (`\label{thrmSR_1}`, $2 \times 2$ $\mathcal{SR}$/$\mathcal{SR}_1$/$\mathcal{SSR}_1$) | `sr1PreserverGenFinTwo`, `preserves_isSignRegular_finTwo_tfae`, `preserves_isStrictlySignRegularOfOrder_one_finTwo_tfae`, `isCompOf_sr1PreserverGenFinTwo_iff_normalForm` | `Papers.arxiv_2408_02428.LowDimPreservers` |
| **Theorem C** (`\label{F}`, fixed $\epsilon$, $m,n \ge 2$) & **Remark 3.4** | `srPatternPreserverGen`, `theorem_C_tfae`, `theorem_C_strict_tfae`, `preserves_isSignRegularWith_iff`, `preserves_isStrictlySignRegularWith_iff` | `PreserverGenerators`, `FixedPatternPreservers` |
| Berman–Hershkowitz–Johnson TN/TP corollaries (L192–193) | `preserves_totallyNonnegative_square_iff`, `preserves_totallyPositive_square_iff`, `preserves_totallyNonnegRect_iff`, `preserves_totallyPositive_iff` | `Papers.arxiv_2408_02428.FixedPatternPreservers` |
| **Remark 1.3** ($2 \le k \le \min\{m,n\}$ coincidence) | `theorem_A_order_k_iff`, `theorem_A_strict_order_k_iff`, `theorem_C_order_k_iff`, `theorem_C_strict_order_k_iff` | `SignRegularPreservers`, `FixedPatternPreservers` |
| **Theorem 2.1** (`\label{G-K}`, Gantmacher–Krein density) | `Matrix.dense_isStrictlySignRegularOfOrderWith`, `Matrix.closure_isStrictlySignRegularOfOrderWith`, `Matrix.closure_isStrictlySignRegularOfOrder`, `Matrix.closure_isStrictlySignRegular` | `PaperLib.Analysis.SignRegularity.{Order,OrderBounded}` |
| **Lemma 2.2** (`\label{lemma_preserver}`, BHJ Lemma 1) | `image_span_eq_of_image_eq`, `image_closure_eq_of_image_eq`, `preserver_closure_and_span_subset` | `Papers.arxiv_2408_02428.Preliminaries` |
| **Proposition 2.3** & **Remark 2.4** | `single_image_same_sign`, `single_image_same_sign_of_preserves_isSignRegularOfOrder`, `image_isSignRegularOfOrder_neg_comp_iff` | `Preliminaries`, `MonomialAction` |
| **Proposition 2.5**, Eq. (2.1), **Remark 2.6** | `IsPosMonomial`, `diagFirstBasis`, `supportSingle`, `toMatrix_diagFirstBasis_isPosMonomial`, `supportSingle_eq_singleton_and_disjoint`, `isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrder` | `Preliminaries`, `MonomialAction` |
| **Propositions 2.7, 2.8, 2.10** & **Remark 2.9** (square $n \ge 3$) | `square_srPreserver_corners`, `square_srPreserver_corner_combos`, `square_srPreserver_rows_cols`, `preserves_isSignRegularOfOrder_square_iff` | `Papers.arxiv_2408_02428.SquareSRPreservers` |
| **Propositions 2.11–2.13, 2.15** & **Remark 2.14** (rectangular $m \neq n$) | `rect_srPreserver_corners`, `rank_apply_onesMatrix_eq_one_rect`, `rect_srPreserver_corner_combos`, `rect_srPreserver_not_transposed_corners`, `rect_srPreserver_rows_cols`, `preserves_isSignRegularOfOrder_rect_iff` | `RectSRCorner`, `RectSRPreservers` |
| **Theorem 2.17** (`\label{Theorem_SSR2}`, $2 \times 2$ $\mathcal{SSR}$) & Table 1 | `ssrPreserverGenFinTwo`, `entryPermLin_isCompOf_finTwo`, `entryPermLin_isCompOf_exchange_transpose_iff`, `det_hadamardLin_entryPermLin_alt_eq_zero`, `preserves_isStrictlySignRegular_finTwo_iff` | `Papers.arxiv_2408_02428.LowDimPreservers` |
| **Propositions 3.1–3.3** (Section 3 fixed-pattern monomiality, corners, rows/cols) | `isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrderWith`, `pattern_srPreserver_corner_combos`, `pattern_srPreserver_rows_cols`, `pattern_srPreserver_prod_perm` | `MonomialAction`, `FixedPatternAction` |
| Intended-domain non-vacuity & separation witnesses | `exists_nontrivial_sr_preserver_rect`, `exists_nontrivial_sr_preserver_square`, `exists_nontrivial_fixedPattern_preserver_rect`, `exists_nontrivial_fixedPattern_preserver_square`, `swapBottomRowLin_preserves_sr_not_ssr_finTwo`, `neg_diagEquivLin_leftExchange_transpose_preserves_ssr_finTwo`, `exists_nontrivial_sr1Preserver_min_eq_one` | `SignRegularPreservers`, `FixedPatternPreservers`, `LowDimPreservers` |

## Module Structure

- `Papers/arxiv_2408_02428.lean` — Root umbrella module exporting all formalized modules.
- `Papers/arxiv_2408_02428/Preliminaries.lean` — Closure/span preserver lemma, automatic invertibility, uniform entry-sign lemma, ordered basis `𝔅`, monomiality, and `2 × 2` minor perturbation arithmetic.
- `Papers/arxiv_2408_02428/MonomialAction.lean` — Composition predicate `IsCompOf`, elementary preserver operators, symmetries, and direct Section 2 & 3 monomiality.
- `Papers/arxiv_2408_02428/TestMatrices.lean` — Test matrices `J` and `J(c)`, leading-submatrix restriction `restrictLeading`, and rank-`1` diagonal factorization.
- `Papers/arxiv_2408_02428/PreserverGenerators.lean` — Generator sets `srPreserverGen`, `srPreserverGenSquare`, `srPatternPreserverGen`, `Matrix.IsDiag` bridges, transpose conjugation, and strict-to-non-strict closure reductions.
- `Papers/arxiv_2408_02428/LowDimPreservers.lean` — Low-dimensional classifications (`2 × 2` `SR`/`SR_1`/`SSR_1`, `2 × 2` `SSR`, and `min m n = 1`) with non-vacuity and separation witnesses.
- `Papers/arxiv_2408_02428/SquareSRPreservers.lean` — Section 2 square (`m = n ≥ 3`) corner, row/column, base `n = 3`, and inductive classification.
- `Papers/arxiv_2408_02428/RectSRCorner.lean` — Section 2 rectangular (`m > n ≥ 2`) corner analysis, rank-`1` `L(J)` theorem, and corner-combination elimination.
- `Papers/arxiv_2408_02428/RectSRPreservers.lean` — Section 2 rectangular (`m ≠ n`, `m, n ≥ 2`) row/column preservation, `3 × 2` base, double induction, and transpose reduction.
- `Papers/arxiv_2408_02428/SignRegularPreservers.lean` — Unified Theorem A, strict counterpart, Remark 1.3 (`SR_k`/`SSR_k`), and non-vacuity witnesses.
- `Papers/arxiv_2408_02428/FixedPatternAction.lean` — Section 3 fixed-pattern corner-combination elimination, row/column preservation, and diagonal factorization.
- `Papers/arxiv_2408_02428/FixedPatternPreservers.lean` — Section 3 inductive classification, Theorem C, Remark 1.3 (`SR_k(ε)`/`SSR_k(ε)`), Berman–Hershkowitz–Johnson TP/TN corollaries, and non-vacuity witnesses.
