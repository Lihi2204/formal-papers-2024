# Newton-Maclaurin Type Inequalities for Linear Combinations of Elementary Symmetric Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shuqi Hu, Changyu Ren, and Ziyi Wang, *Newton-Maclaurin type inequalities for linear combinations of elementary symmetric functions* (`arXiv:2410.13913`, DOI: `10.1017/prm.2025.26`).

## Formalization Notes

The following four mathematical discrepancies appear in the compiled source `main.tex` (`arXiv:2410.13913`, Shuqi Hu, Changyu Ren, and Ziyi Wang, *Newton-Maclaurin type inequalities for linear combinations of elementary symmetric functions*). For each item, the Lean formalization includes a compiling counterexample under the paper's literal assumptions together with a proof of the sharp amended statement.

### 1. Differentiation Direction in Lemma 9 (Section 2, `lines 425–428`)

- **Compiled statement**: "Further, if $Q$ is one of these equations, and it has a multiple root $\gamma$, then $\gamma$ is also a higher multiplicity root of the equation which is derived from the differentiation of $Q$."
- **Note**: Differentiating a univariate polynomial $Q$ lowers the multiplicity of a finite multiple root $\gamma$ by $1$ rather than increasing it. For example, for $F(x, y) = (x - y)^2 (x + y)$, the root $\gamma = 1$ has multiplicity $2$ in $F(x, 1) = 0$ and multiplicity $1$ in $\partial_x F(x, 1) = 0$. The classical Sylvester–Newton multiplicity rule propagates multiplicity *upward* from a partial derivative back to $Q$: if a partial derivative of $Q$ has a multiple root $\gamma$ (of multiplicity $\ge 2$, with $\gamma \neq 0$ for $\partial_y$), then $\gamma$ is a root of $Q$ of multiplicity one greater.
- **Formalized counterexample & repair**:
  - Counterexample: `Papers.arxiv_2410_13913.realRootedHomogeneous_pderiv_zero_multiplicity_drop_counterexample` (`HomogeneousRealRoots.lean`).
  - Adjusted formulations: `Papers.arxiv_2410_13913.IsRealRootedHomogeneous.rootMultiplicity_eq_succ_of_pderiv_zero`, `Papers.arxiv_2410_13913.IsRealRootedHomogeneous.rootMultiplicity_eq_succ_of_pderiv_one`, and `Papers.arxiv_2410_13913.IsRealRootedHomogeneous.rootMultiplicity_add_of_iterate_pderiv` (`HomogeneousRealRoots.lean`).

### 2. Equal-Parameter Ratio Condition in Theorem 1 (Eq. (1.7), `lines 234–236`) and Lemma 7 (`lines 371–373`)

- **Compiled statement**: In Theorem 1 (Eq. (1.7)) and Lemma 7, the non-constant, nonzero equality case of $S_k^2(x) \ge S_{k-1}(x) S_{k+1}(x)$ is written as
  $$\frac{S_k(x)}{S_{k-1}(x)} = \frac{S_{k+1}(x)}{S_k(x)} = -\alpha = -\beta.$$
- **Note**: When $\alpha \neq \beta$ and $n - 1$ coordinates of $x$ equal $-\alpha$ (or $-\beta$), equality holds with nonzero sides and common ratio $-\alpha$ (or $-\beta$) without requiring $\alpha = \beta$. Specifically, for $n = 4$, $k = 3$, $\alpha = 1$, $\beta = 2$, and $x = (0, -1, -1, -1)$, we have $S_2(x) S_4(x) = S_3(x)^2 \neq 0$ with $S_3(x) / S_2(x) = S_4(x) / S_3(x) = -1 = -\alpha \neq -\beta$. The necessary and sufficient ratio condition is the disjunction of common ratio $-\alpha$ or common ratio $-\beta$.
- **Formalized counterexample & repair**:
  - Counterexample: `Papers.arxiv_2410_13913.threeTermMean_eq_ratio_counterexample` (`ThreeTermInequalities.lean`).
  - Adjusted formulations: `Papers.arxiv_2410_13913.threeTermMean_four_mul_eq_sq_iff` and `Papers.arxiv_2410_13913.threeTermMean_mul_eq_sq_iff` (`ThreeTermInequalities.lean`).

### 3. Missing Endpoint Sign Condition in Corollaries 3 and 6 (`lines 281–290`; `lines 338–347`)

- **Compiled statement**: For $3 \le l < k \le n$ (respectively $s + 1 \le l < k \le n$), assuming $S_q(x) \ge 0$ (respectively $S_{q; s}(x) \ge 0$) only for $q = l, \dots, k - 1$, Corollaries 3 and 6 conclude $S_l(x) S_{k-1}(x) \ge S_{l-1}(x) S_k(x)$ (respectively $S_{l; s}(x) S_{k-1; s}(x) \ge S_{l-1; s}(x) S_{k; s}(x)$).
- **Note**: When $k \ge l + 2$ and both outer terms $S_{l-1}(x) < 0$ and $S_k(x) < 0$ (respectively $S_{l-1; s}(x) < 0$ and $S_{k; s}(x) < 0$), multiplying the interior log-concavity ratios reverses direction across the negative endpoints. For $x = (-10, -10, -10, 6, 10)$, $\alpha = \beta = 0$ (and $s = 1$), $l = 3$, $k = 5$, we have $S_3(x) = 200 > 0$ and $S_4(x) = 400 > 0$, yet $S_3(x) S_4(x) = 80000 < 720000 = S_2(x) S_5(x)$. Requiring $k = l + 1 \lor S_{l-1}(x) \ge 0 \lor S_k(x) \ge 0$ (and analogously for $S_{\cdot; s}$) restores the inequality.
- **Formalized counterexamples & repairs**:
  - Counterexamples: `Papers.arxiv_2410_13913.threeTermMean_cor4_endpoint_sign_counterexample` (`ThreeTermInequalities.lean`) and `Papers.arxiv_2410_13913.binomSymmMean_cor7_endpoint_sign_counterexample` (`BinomialInequalities.lean`).
  - Adjusted formulations: `Papers.arxiv_2410_13913.threeTermMean_mul_ge_of_nonneg` (`ThreeTermInequalities.lean`) and `Papers.arxiv_2410_13913.binomSymmMean_mul_ge_of_nonneg` (`BinomialInequalities.lean`).

### 4. Sign-Alignment Condition $c d \ge 0$ in Section 2 Complex-Root Counterexample, Case 2 (`lines 651–674`)

- **Compiled statement**: When $t^2 + a t + b$ has non-real complex roots $-c \pm i d$ ($d \neq 0$) with $|c| < |d|$, Case 2 chooses $z_0 = ((n - 3) d, (n - 3) d, -d, \dots, -d)$ and bounds
  $$(n - 1) c^4 + 2 (n - 4) c^2 d^2 - 4 (n - 4) c d^3 - 4 d^4 \le (n - 1) c^4 - 2 (n - 4) c d^3 - 4 d^4 < 0.$$
- **Note**: Both inequality steps assume $c d \ge 0$ (i.e., choosing the sign of $d$ in $-c \pm i d$ to match the sign of $c$). When $|c| < |d|$ and $c d < 0$, the witness $z_0 = ((n - 3) d, (n - 3) d, -d, \dots, -d)$ can fail: for $n = 5$, $c = -99/100$, and $d = 1$, we have $|c| < |d|$ and $d \neq 0$, yet $[S_3'(z_0)]^2 > S_2'(z_0) S_4'(z_0)$. Replacing $d$ by $-d$ when $c d < 0$ preserves $(2 c, c^2 + d^2)$ and ensures $c (-d) > 0$, restoring the counterexample unconditionally for every $a^2 < 4 b$ and $n \ge 4$.
- **Formalized counterexample & repair**:
  - Counterexample: `Papers.arxiv_2410_13913.quadSymmMean_complex_counterexample_case2_neg_prod_counterexample` (`ComplexRootsCounterexample.lean`).
  - Adjusted formulations: `Papers.arxiv_2410_13913.quadSymmMean_complex_counterexample_case2_of_mul_nonneg` and `Papers.arxiv_2410_13913.exists_quadSymmMean_complex_counterexample` (`ComplexRootsCounterexample.lean`).

## Source & Attribution

- **Title**: *Newton-Maclaurin type inequalities for linear combinations of elementary symmetric functions*
- **Author(s)**: Shuqi Hu, Changyu Ren, Ziyi Wang
- **Copyright**: Copyright © 2025 Shuqi Hu, Changyu Ren, Ziyi Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.13913 (`arXiv:2410.13913v1`); DOI: https://doi.org/10.1017/prm.2025.26; Proceedings of the Royal Society of Edinburgh Section A: Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, intermediate lemmas, main theorems, corollaries, remarks, counterexamples, and adjusted formulations from `main.tex` (`arXiv:2410.13913`) are formalized in Lean 4 inside `namespace Papers.arxiv_2410_13913` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s.

Four minor mathematical discrepancies in the preprint (detailed in `## Formalization Notes`) are accompanied by compiling counterexamples under the literal statements together with proofs of the sharp amended statements.

## Module Map

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2410_13913/Defs.lean) | Section 1 (`lines 107–130`), Section 2 (Eq. (2.7)), Section 3 (`lines 764–779`) | Elementary symmetric sums `elemSymm` ($\sigma_k$), normalized means `elemSymmMean` ($E_k$), Gårding cone `gardingCone` ($\Gamma_k$), coordinate deletion (`elemSymm_pair_tail`, `elemSymm_pair_decomp_equiv`), and constant-shift expansions (`elemSymm_add_const`, `elemSymmMean_add_const`). |
| [`Operators.lean`](Papers/arxiv_2410_13913/Operators.lean) | Section 1 (`lines 219–223, 252–256, 298–304, 330–334`), Section 2 (`lines 603–610`) | Three-term symmetric mean `threeTermMean` ($S_k$), general quadratic symmetric mean `quadSymmMean` ($S_k'$), binomial $(s + 1)$-term symmetric mean `binomSymmMean` ($S_{k; s}$), Pascal recurrences (`binomSymmMean_succ_left`), shifted-mean expansions (`binomSymmMean_eq_sum_add_const`), and collapsed evaluations (`binomSymmMean_eq_of_compl_eq_neg`). |
| [`HomogeneousRealRoots.lean`](Papers/arxiv_2410_13913/HomogeneousRealRoots.lean) | Section 2, Lemma 9 (`lines 413–429`) | Bivariate homogeneous real-rooted polynomials `IsRealRootedHomogeneous`, closure under partial and directional derivatives (`IsRealRootedHomogeneous.pderiv_zero`, `pderiv_one`, `iterate_pderiv`, `dirDeriv`), sharp upward root-multiplicity propagation (`rootMultiplicity_eq_succ_of_pderiv_zero`, `rootMultiplicity_add_of_iterate_pderiv`), and downward-drop counterexample (`realRootedHomogeneous_pderiv_zero_multiplicity_drop_counterexample`). |
| [`SymmetricSlice.lean`](Papers/arxiv_2410_13913/SymmetricSlice.lean) | Section 1 (Eqs. (1.1), (1.2)), Section 2 (Eqs. (2.3)–(2.5)), Section 3 | Bivariate generating polynomial `homogProdPoly`, mixed partial-derivative symmetric slices `sliceHomogPoly`, projective root extraction (`exists_projective_roots_of_sliceHomogPoly`), classical Newton-Maclaurin inequalities (`elemSymmMean_mul_le_sq`, `elemSymmMean_rpow_le_of_mem_gardingCone`), and log-concave chain lemmas (`rpow_inv_le_of_logConcave`, `mul_ge_of_logConcave`). |
| [`ThreeTermInequalities.lean`](Papers/arxiv_2410_13913/ThreeTermInequalities.lean) | Section 1 (Theorem 1, Remark 2, Corollary 3), Section 2 (Lemma 7, Eqs. (2.2), (2.6)) | Four-variable sum-of-squares identity (`threeTermMean_four_identity`) and Lemma 7 (`threeTermMean_four_mul_le_sq`, `threeTermMean_four_mul_eq_sq_iff`), Theorem 1 (`threeTermMean_mul_le_sq`, `threeTermMean_mul_eq_sq_iff`, `threeTermMean_two_mul_le_sq`, `threeTermMean_rpow_le`), Remark 2 (`threeTermMean_remark_equal_params_ratio`), and Corollary 3 (`threeTermMean_mul_ge_of_nonneg`). |
| [`ComplexRootsCounterexample.lean`](Papers/arxiv_2410_13913/ComplexRootsCounterexample.lean) | Section 2 (`lines 601–691`, Remark 10, Eqs. (2.8), (2.9)) | Complex-root counterexamples for $t^2 + a t + b$ with $a^2 < 4 b$: Case 1 (`quadSymmMean_complex_counterexample_case1`), Case 2 (`quadSymmMean_complex_counterexample_case2_of_mul_nonneg`, `quadSymmMean_complex_counterexample_case2_neg_prod_counterexample`), unconditional existence (`exists_quadSymmMean_complex_counterexample`), and $k = 4, 5$ counterexamples (`quadSymmMean_complex_counterexample_k4`, `quadSymmMean_complex_counterexample_k5`). |
| [`BinomialIdentities.lean`](Papers/arxiv_2410_13913/BinomialIdentities.lean) | Section 3, Equations 1–2 (Eqs. (3.2), (3.3)) & Lemma 11 (Eq. (3.1)) | Top-dimensional Newton identity (`elemSymmMean_top_newton_sum_sq`), shift invariance (`binomSymmMean_top_shift_newton_eq`), top-dimensional sum-of-squares identity (`binomSymmMean_top_sum_sq`), $s = 3, k = 4, n = 5$ ten-term specialization (`binomSymmMean_top_four_special`), and Lemma 11 (`binomSymmMean_top_mul_le_sq`, `binomSymmMean_top_mul_eq_sq_iff`). |
| [`BinomialInequalities.lean`](Papers/arxiv_2410_13913/BinomialInequalities.lean) | Section 1 (Theorem 4, Remark 5, Corollary 6, Ren $s = 1$), Section 3 (`lines 954–1035`) | Theorem 4 (`binomSymmMean_mul_le_sq`, `binomSymmMean_mul_eq_sq_iff`, `binomSymmMean_low_mul_le_sq`, `binomSymmMean_rpow_le`), collapsed-root remark (`binomSymmMean_remark_collapsed_ratio`), Ren's $s = 1$ theorem (`binomSymmMean_one_mul_le_sq`, `binomSymmMean_one_rpow_le`), and Corollary 6 (`binomSymmMean_mul_ge_of_nonneg`). |
