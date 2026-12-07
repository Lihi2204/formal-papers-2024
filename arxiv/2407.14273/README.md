# Formalization of `arXiv:2407.14273`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of:

> Kumar Balasubramanian, Krishna Kaipa, and Himanshi Khurana,
> *On the cardinality of matrices with prescribed rank and partial trace over a finite field*,
> Linear Algebra and its Applications (2025), `arXiv:2407.14273`.

Source LaTeX: `cardinality.tex`.
Umbrella Lean module: [`Papers/arxiv-2407.14273.lean`](Papers/arxiv_2407_14273/) (`'Papers.arxiv_2407_14273'`).

## Source & Attribution

- **Title**: *On the cardinality of matrices with prescribed rank and partial trace over a finite field*
- **Author(s)**: Kumar Balasubramanian, Krishna Kaipa, Himanshi Khurana
- **Copyright**: Copyright © 2024 Kumar Balasubramanian, Krishna Kaipa, Himanshi Khurana (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.14273v3 (`arXiv:2407.14273v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Reusable Infrastructure

General finite-field matrix rank enumeration and finite $q$-binomial theory were placed in Layer 3 (`PaperLib`), while all paper-specific partial-trace theorems live in Layer 4 (`Papers/arxiv-2407.14273/`):

- **Layer 3 (`PaperLib`)**:
  - [`PaperLib/LinearAlgebra/FiniteDimensional/MatrixRankCount.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/FiniteDimensional/MatrixRankCount.lean): Cauchy finite $q$-binomial theorem (`prod_sub_mul_pow_eq_sum_qBinom`, `prod_one_sub_mul_pow_eq_sum_qBinom`), algebraic $q$-Vandermonde identity (`qBinom_add_eq_sum`), finite $q$-Pochhammer polynomial (`qPochhammerPoly`), general linear group cardinality (`Matrix.cardGL`, `Matrix.natCard_GL_eq_cardGL`), Landsberg's finite-field matrix rank count (`Matrix.rankCount`, `Matrix.natCard_rank_eq`, `Matrix.natCard_fin_rank_eq`, `Matrix.sum_rankCount_eq_pow`), and matrix rank generating polynomials (`Matrix.rankPoly`, `Matrix.rankPoly_succ_left`, `Matrix.rankPoly_succ_sq`, `Matrix.rankPoly_sq_rec`).
  - Also reuses `PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial` (`qBinom`), `PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal` (`Matrix.rankNormalForm`, `Matrix.exists_isUnit_mul_mul_eq_rankNormalForm`), and `PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer` (`TauCeti.qPochhammer`).
- **Layer 4 (`Papers/arxiv_2407_14273/`, namespace `Papers.arxiv_2407_14273`)**:
  - [`Basic.lean`](Papers/arxiv_2407_14273/Basic.lean): `partialTrace`, `traceLevelSet`, `partialTraceRankSet`, `partialTraceCard`, `traceDiff`, `partialTracePoly`, `traceDiffPoly`, `traceDiffFormula`, trace-level equivalence (`natCard_traceLevelSet`), scaling symmetry (`partialTraceCard_eq_one_of_ne_zero`, `partialTraceCard_zero_add_mul_one`), simultaneous row-and-column recurrence (`partialTraceCard_succ_succ_succ`, `traceDiff_succ_succ_succ`, `traceDiffPoly_succ_succ_succ`), generating-function theorem `traceDiffPoly_eq`, main rectangular formula `traceDiff_eq_traceDiffFormula`, and `traceDiff_left_eq` / `traceDiff_sq_self`.
  - [`Kravchuk.lean`](Papers/arxiv_2407_14273/Kravchuk.lean): $q$-binomial absorption (`qBinom_mul_qBinom`), $q$-Kravchuk polynomials (`qKravchuk`, `qKravchukDelsarte`, `qKravchuk_eq_qKravchukDelsarte`, `qKravchukPoly`), Delsarte's formula (`delsarteTraceDiff`, `traceDiff_eq_delsarte`), and the Beelen--Ghorpade formula (`beelenGhorpadeTraceDiff`, `traceDiff_eq_beelenGhorpade`).
  - [`Recurrence.lean`](Papers/arxiv_2407_14273/Recurrence.lean): additive character Gauss sums (`sum_addChar_trace_mul`, `sum_addChar_units_trace_mul`), Section 4 row-step recurrences (`partialTracePoly_succ_left`, `traceDiffPoly_succ_left`), Section 3 square-matrix recurrences (`partialTracePoly_sq_rec`, `partialTraceCard_sq_rec`, `traceDiffPoly_sq_rec`, `traceDiffPoly_sq_eq`), Main Theorem for square matrices (`traceDiff_sq_eq`, `partialTraceCard_sq_one_rat`, `partialTraceCard_sq_zero_rat`), and $k = 1$ / Li--Hu $r = n$ specializations (`traceDiff_sq_one`, `traceDiff_sq_rank_self`, `sum_addChar_trace_mul_rank_self`).
  - [`Equidistribution.lean`](Papers/arxiv_2407_14273/Equidistribution.lean): affine hyperplane sums and zero-sum identities (`natCard_trace_mul_eq`, `sum_natCard_traceLevelSet`, `sum_partialTraceCard`, `sum_traceDiff_eq_zero`, `traceDiffPoly_eval_one_eq_zero`), normalized trace difference `normTraceDiff`, Delsarte symmetry (`normTraceDiffSymmSum`, `normTraceDiff_eq_symmSum`, `normTraceDiff_symm`), and Delsarte's ${}_2\phi_2$ basic hypergeometric identities (`delsartePhi22`, `normTraceDiff_eq_delsartePhi22`, `normTraceDiff_eq_sum_rankCount_div`, `normTraceDiff_eq_tsum_rankCount_div`).
  - [`Asymptotics.lean`](Papers/arxiv_2407_14273/Asymptotics.lean): alternating-sum term monotonicity (`traceDiffTerm`, `traceDiffTerm_succ_div`, `traceDiffTerm_succ_lt`), sharp $q = 2$ exception (`traceDiffTerm_two_succ_lt`, `traceDiffTerm_two_zero_lt_one`, `traceDiff_two_except_lt_neg`), sign proposition (`normTraceDiff_sign`, `traceDiff_sign`, `normTraceDiff_sign_card_two`, `traceDiff_sign_card_two`), $q$-Pochhammer upper bound (`normTraceDiffBound`, `abs_normTraceDiff_le`, `abs_normTraceDiff_le_of_le`, `abs_normTraceDiff_real_le_of_le`), Big-O and finite-field asymptotics (`normTraceDiffOfNat_isBigO`, `abs_normTraceDiff_eventually_le`, `exists_abs_normTraceDiff_le`), and exponent positivity (`traceDiff_asymptoticExponent_nonneg`, `traceDiff_asymptoticExponent_pos`).

## Formalization Notes

Every theorem, proposition, lemma, and corollary in `cardinality.tex` is mathematically true as stated. Harmless prose and intermediate display typos in `cardinality.tex` (e.g., missing $q^k$ in the Section 5 opening prose display at line 666, an omitted intermediate factor at line 725 before the symmetric $q$-Pochhammer formula for $h_{m \times n, r, k}$, strict $<$ on the lower intermediate display at line 780, $a < b$ vs $a \le b$ at line 821, and $E = kr > 0$ assuming $k, r > 0$ at line 845) do not affect any theorem statement.
