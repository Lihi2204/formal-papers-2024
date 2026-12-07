# New tools for the study of Bochner differential operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of L. M. Anguas and D. Barrios Rolanía, *"New tools for the study of Bochner differential operators"* (`arXiv:2410.07449v1`), compiled under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *New tools for the study of Bochner differential operators*
- **Author(s)**: L. M. Anguas, D. Barrios Rolanía
- **Copyright**: Copyright © 2024 L. M. Anguas, D. Barrios Rolanía (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.07449 (`arXiv:2410.07449v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

For an order-$N$ Bochner differential operator $L = \sum_{i=0}^N a_i(x)\partial_x^i$ on polynomials with $\deg(a_i) \le i$, Anguas and Barrios Rolanía study the associated triangular array
$$\delta_n^{(k)} = \sum_{i=k}^n \binom{n}{i} i!\, a_{i, i-k}$$
and its applications to direct, bispectral, and inverse polynomial eigenvalue problems. All definitions and theorems are formalized over arbitrary commutative rings $R$ or fields $K$ of characteristic zero (`[CharZero K]`), together with concrete non-degenerate instantiations over $\mathbb{R}$ and $\mathbb{Q}$.

## Module Map

- [`Papers/arxiv_2410_07449.lean`](Papers/arxiv_2410_07449/) — Umbrella module re-exporting all five formalization modules.
- [`Papers/arxiv_2410_07449/Auxiliary.lean`](Papers/arxiv_2410_07449/Auxiliary.lean) — Alternating binomial identities (Lemmas 1–4), partial-fraction decomposition of linear products, combinatorial finite-order kernel identities, and triangular binomial-factorial inversion (Theorem 1).
- [`Papers/arxiv_2410_07449/DirectProblem.lean`](Papers/arxiv_2410_07449/DirectProblem.lean) — `BochnerOperator`, `IsMonicDegSeq`, `IsEigenpolynomialSeq`, `(p + 2)`-term difference recurrences (`SatisfiesRecurrence`, `IsBispectralSeq`), the triangular $\delta_n^{(k)}$ eigenpolynomial system and eigenvalue identity $\mu_n = \delta_n^{(0)}$ (Theorem 2), upper-Hessenberg determinantal formula for eigenpolynomial coefficients (Theorem 3), finite-order recurrence for $\delta_n^{(k)}$ when $n > N$ (Theorem 4), reduced determinantal formula for $n - i \ge N$ (Corollary 1), and the order-$2$ eigenvalue formula (Remark 1).
- [`Papers/arxiv_2410_07449/ClassicalExamples.lean`](Papers/arxiv_2410_07449/ClassicalExamples.lean) — Verification of the order-$2$ eigenvalue formula of Remark 1 on Jacobi, Laguerre, and Hermite differential operators and their monic orthogonal polynomial eigenfunctions.
- [`Papers/arxiv_2410_07449/ExampleOperator.lean`](Papers/arxiv_2410_07449/ExampleOperator.lean) — Analysis of the Shapiro–Horozov–Tater operator $L = \sum_{i=1}^N c_i x^{i-1} \partial_x^i + x \partial_x$: explicit formulas for $\delta_n^{(k)}$ and unique monic eigenpolynomials $P_n(x)$, proof of the $(N + 1)$-term recurrence relation and bispectrality (Theorem 5), and a non-degenerate order-$3$ ($4$-term recurrence) instantiation over $\mathbb{Q}$.
- [`Papers/arxiv_2410_07449/InverseProblem.lean`](Papers/arxiv_2410_07449/InverseProblem.lean) — Reconstruction of the upper-Hessenberg array $\delta_n^{(k)}$, candidate coefficient polynomials $a_n(x)$, and infinite-order differential operator $L = \sum_{i=0}^{+\infty} a_i(x)\partial_x^i$ from $(\{\mu_n\}, \{P_n\})$, unconditional proof that $L P_n = \mu_n P_n$, necessary and sufficient order-$N$ truncation criterion and uniqueness of the realizing Bochner operator (Theorem 6), and a non-degenerate order-$2$ benchmark on $P_n(x) = (x + 1)^n$ with sharpness at $N = 1$.

## Source Correspondence

All statements correspond to `arXiv:2410.07449v1`:

| Source item | Paper reference | Lean module | Main Lean declaration(s) |
|:--- |:--- |:--- |:--- |
| Section 1 setup | Section 1, Eqs. (1)–(4) | `DirectProblem` | `BochnerOperator`, `BochnerOperator.IsEigenpolynomialSeq`, `diffOpApply`, `SatisfiesRecurrence`, `BochnerOperator.IsBispectralSeq` |
| Theorem 1 | Section 1, Theorem 1, Eqs. (5)–(6) | `Auxiliary` | `delta_eq_iff_factorial_mul_coeff_eq`, `delta_eq_iff_coeff_eq_div_factorial` |
| Lemma 1 | Section 2, Lemma 1, Eqs. (7)–(8) | `Auxiliary` | `alt_sum_choose_mul_choose_eq_zero`, `alt_sum_choose_mul_choose_Icc`, `alt_sum_choose_add_succ` |
| Lemma 2 | Section 2, Lemma 2, Eq. (9) | `Auxiliary` | `alt_sum_choose_div_add`, `alt_sum_choose_div_add_range` |
| Lemma 3 | Section 2, Lemma 3, Eq. (10) | `Auxiliary` | `alt_sum_choose_mul_choose_shift` |
| Lemma 4 | Section 2, Lemma 4, Eq. (12) | `Auxiliary` | `weighted_alt_sum_choose_mul_choose` |
| Section 3 setup | Section 3, Eqs. (23)–(25) | `DirectProblem` | `BochnerOperator.IsNormalized`, `BochnerOperator.shiftConst`, `BochnerOperator.delta` |
| Theorem 2 | Section 3, Theorem 2, Eqs. (26)–(27) | `DirectProblem` | `BochnerOperator.eigenEq_iff_delta_sum`, `BochnerOperator.eigenvalue_eq_delta_zero`, `BochnerOperator.exists_unique_isEigenpolynomialSeq` |
| Theorem 3 | Section 3, Theorem 3, Eq. (28) | `DirectProblem` | `BochnerOperator.coeffHessenbergMatrix`, `BochnerOperator.eigenpoly_coeff_eq_det_hessenberg` |
| Theorem 4 | Section 3, Theorem 4, Eqs. (32), (38) | `DirectProblem`, `Auxiliary` | `BochnerOperator.delta_eq_sum_of_gt`, `BochnerOperator.delta_eq_zero_of_gt_order`, `partial_fraction_prod_sub` |
| Corollary 1 | Section 3, Corollary 1 | `DirectProblem` | `BochnerOperator.coroHessenbergMatrix`, `BochnerOperator.eigenpoly_coeff_eq_coro_det` |
| Remark 1 | Section 3, Remark 1 | `DirectProblem`, `ClassicalExamples` | `BochnerOperator.eigenvalue_order_two_eq`, `jacobi_eigenvalue_order_two`, `laguerre_eigenvalue_order_two`, `hermite_eigenvalue_order_two` |
| Section 4 setup | Section 4, Eqs. (41), (43)–(44) | `ExampleOperator` | `shapiroOperator`, `shapiroOperator_delta_zero`, `shapiroOperator_delta_one`, `shapiroOperator_delta_of_one_lt`, `shapiroEigenpoly`, `exists_unique_isEigenpolynomialSeq_shapiroOperator` |
| Theorem 5 | Section 4, Theorem 5 | `ExampleOperator` | `shapiroAlphaStep`, `shapiroRecCoeff`, `shapiroOperator_eigenpoly_recurrence`, `isBispectralSeq_shapiroOperator` |
| Section 5 setup | Section 5, Eqs. (58)–(61) | `InverseProblem` | `inverseDelta`, `inverseCoeffPoly`, `infDiffOp`, `inverseInfOp`, `inverseInfOp_apply_eigenpoly` |
| Theorem 6 | Section 5, Theorem 6 | `InverseProblem` | `SatisfiesOrderBound`, `inverse_problem_iff`, `inverse_problem_normalized_iff`, `exists_bochnerOperator_isEigenpolynomialSeq_iff`, `existsUnique_bochnerOperator_isEigenpolynomialSeq` |
