# $a$-Potent Schwarz Matrices and Bessel-Like Jacobi Polynomials (`arXiv:2406.11032`)

Lean 4 formalization of Alexander Dyachenko, Carlos M. da Fonseca, and Mikhail Tyaglov,
*"$a$-potent Schwarz matrices and Bessel-like Jacobi polynomials"* (`arXiv:2406.11032`).

## Formalization Notes

Discrepancies identified in the compiled LaTeX source `DyachFonsTyagl_SchwarzMatrices.tex` (`arXiv:2406.11032v1`, 2024-06-16) during Lean 4 formalization, together with machine-checked counterexamples and amended statements inside `namespace Papers.arxiv_2406_11032`.

### 1. Second numerator in the partial-fraction expansion of $R(z)$

- **Source location**: Section 2, Theorem 2.1, `DyachFonsTyagl_SchwarzMatrices.tex`, line 253.
- **Note**: The partial-fraction decomposition of $R(z) = q(z)/p(z)$ is printed as
  $$R(z) = \frac{\alpha_1}{z - a} + \frac{\alpha_1}{(z - a)^2} + \cdots + \frac{\alpha_n}{(z - a)^n},$$
  repeating $\alpha_1$ in the second numerator instead of $\alpha_2$. The Taylor expansion on lines 270–277 of the proof uses $\alpha_k$ for all $k = 1, \dots, n$, so the second numerator is $\alpha_2$.
- **Lean counterexample**: `Papers.arxiv_2406_11032.theorem_rat_func_paper_discrepancy` (`Papers/arxiv_2406_11032/MomentsAndSeries.lean`), instantiated at $n = 3, a = 1, z = 2$, where $\alpha_2 = -6 \neq -3 = \alpha_1$.
- **Formalized statement**: `Papers.arxiv_2406_11032.eval_schwarzQBinomPoly_div` (`Papers/arxiv_2406_11032/MomentsAndSeries.lean`).

### 2. Argument scaling $p_m(2n)$ vs. $p_m(n)$ in the moment formula

- **Source location**: Section 2, Remark 2.2, `DyachFonsTyagl_SchwarzMatrices.tex`, lines 330 and 364.
- **Note**: With $p_0(x) = 1$, $p_1(x) = x$, and $p_{m+1}(x) = x p_m(x) + m(m+1) p_{m-1}(x)$, the source writes
  $$s_m(n) = -\frac{a^{m+1} n}{(m+1)!}\, p_m(n) \quad \text{and} \quad p_m(n) = (m+1)!\, {}_2F_1\left(\begin{matrix}-m, 1-n \\ 2\end{matrix}\,\Big|\,2\right) = \frac{m!}{i^m} P_m^{(1)}\left(in; \frac{\pi}{2}\right).$$
  Because $s_1(n) = -a^2 n^2$ whereas $p_1(n) = n$ gives $-a^2 n^2 / 2$, the polynomial argument in $p_m$ is $2n$ rather than $n$ (while the Meixner–Pollaczek argument $in$ is already correct):
  $$s_m(n) = -\frac{a^{m+1} n}{(m+1)!}\, p_m(2n) \quad \text{and} \quad p_m(2n) = (m+1)!\, {}_2F_1\left(\begin{matrix}-m, 1-n \\ 2\end{matrix}\,\Big|\,2\right) = \frac{m!}{i^m} P_m^{(1)}\left(in; \frac{\pi}{2}\right).$$
- **Lean counterexample**: `Papers.arxiv_2406_11032.remark_moments_paper_discrepancy` (`Papers/arxiv_2406_11032/MomentsAndSeries.lean`), instantiated at $n = 1, m = 1, a = 1$, where $s_1(1) = -1 \neq -1/2$.
- **Amended theorems**: `Papers.arxiv_2406_11032.eval_momentPolyP_two_mul_eq_div_momentS`, `eval_momentPolyP_two_mul_eq_hypergeometric`, and `eval_momentPolyP_two_mul_eq_meixnerPollaczekOne` (`Papers/arxiv_2406_11032/MomentsAndSeries.lean`).

### 3. Pochhammer index shift $(n+1)_j$ vs. $(n)_j$ in the Pascal factorization

- **Source location**: Section 2, Remark 2.6, `DyachFonsTyagl_SchwarzMatrices.tex`, lines 768 and 791.
- **Note**: In the matrix factorizations of $\left[\binom{n}{i+j-1}\right]_{i,j=1}^m$ and $\left[\frac{1}{(i+j-1)!}\right]_{i,j=1}^m$, the middle diagonal factors are printed as $\mathrm{diag}[(n)_j]_{j=0}^{m-1}$ and $\mathrm{diag}[1/(m)_j]_{j=0}^{m-1}$. Since $(n)_0 = 1$ and $(n)_1 = n$, the $j = 1$ entry must be $n + 1$, so the Pochhammer factors are $(n+1)_j$ and $1/(m+1)_j$ respectively.
- **Lean counterexample**: `Papers.arxiv_2406_11032.remark_pascal_paper_discrepancy` (`Papers/arxiv_2406_11032/HankelMinors.lean`), instantiated at $n = 2, m = 2$.
- **Amended theorems**: `Papers.arxiv_2406_11032.binomHankelMatrix_eq_diagonal_mul_invFactorialHankel_mul_diagonal_mul_pascalInv` and `invFactorialHankel_one_eq_inv_diagonal_mul_binomHankelMatrix_mul_pascal_mul_inv_diagonal` (`Papers/arxiv_2406_11032/HankelMinors.lean`).

### 4. Exponent $(1 - z)^{k - n}$ vs. $(1 - z)^{n - k}$ in the Rodrigues formula at $a = 1$

- **Source location**: Section 3.1, `DyachFonsTyagl_SchwarzMatrices.tex`, line 967.
- **Note**: The Rodrigues formula for $P_k(z)\big|_{a=1} = \widehat{P}_k^{(-n, n)}(z)$ is printed as
  $$P_k(z)\big|_{a=1} = \frac{(-1)^k}{(k+1)_k}\left(\frac{1-z}{1+z}\right)^n \frac{d^k}{dz^k}\left[(1-z)^{n-k}(1+z)^{n+k}\right].$$
  For Jacobi parameter $\alpha = -n$, the standard Rodrigues weight exponent is $\alpha + k = k - n$, so the factor inside the $k$-th derivative is $(1 - z)^{k - n}(1 + z)^{n + k}$ (equivalently, $(1 + z)^n P_k(z)\big|_{a=1} = \frac{(-1)^k}{(k+1)_k}(1 - z)^n \frac{d^k}{dz^k}[(1 - z)^{k - n}(1 + z)^{n + k}]$ as a polynomial identity).
- **Lean counterexample**: `Papers.arxiv_2406_11032.rodrigues_paper_discrepancy` (`Papers/arxiv_2406_11032/BesselLikeJacobiPoly.lean`), instantiated at $n = 2, k = 1, z = 0$, where $P_1(0) = -2 \neq -1$.
- **Amended theorems**: `Papers.arxiv_2406_11032.rodrigues_besselLikePoly_one` and `eval_besselLikePoly_one_rodrigues` (`Papers/arxiv_2406_11032/BesselLikeJacobiPoly.lean`).

### 5. Factor of $2$ in the Bessel inverse Fourier transform series

- **Source location**: Section 3.3, `DyachFonsTyagl_SchwarzMatrices.tex`, line 1495.
- **Note**: The inverse Fourier transform of the Bessel distributional weight is displayed as
  $$F^{-1}w(t) = -\frac{1}{2\pi}\sum_{k=0}^{+\infty}\frac{2^{k+1}(it)^k}{k!(k+1)!} = -\frac{I_1(\sqrt{8it})}{\pi\sqrt{8it}}.$$
  Because $I_1(w)/w = \frac{1}{2}\sum_{k=0}^{\infty}\frac{(w/2)^{2k}}{k!(k+1)!} = \frac{1}{2}\sum_{k=0}^{\infty}\frac{2^k(it)^k}{k!(k+1)!}$ for $w = \sqrt{8it}$, the series with numerator $2^{k+1}$ evaluates to $-\frac{2 I_1(\sqrt{8it})}{\pi\sqrt{8it}}$ (twice the right-hand side for $t \neq 0$), whereas replacing $2^{k+1}$ by $2^k$ matches $-\frac{I_1(\sqrt{8it})}{\pi\sqrt{8it}}$.
- **Lean counterexample**: `Papers.arxiv_2406_11032.besselInverseFourier_paper_discrepancy` (`Papers/arxiv_2406_11032/BesselPolynomials.lean`), instantiated at $t = -i$.
- **Amended theorems**: `Papers.arxiv_2406_11032.besselInverseFourier_eq_besselI` and `besselInverseFourier_normalized_eq_besselI` (`Papers/arxiv_2406_11032/BesselPolynomials.lean`).

## Source & Attribution

- **Title**: *$a$-potent Schwarz matrices and Bessel-like Jacobi polynomials*
- **Author(s)**: Alexander Dyachenko, Carlos M. da Fonseca, Mikhail Tyaglov
- **Copyright**: Copyright © 2024 Alexander Dyachenko, Carlos M. da Fonseca, Mikhail Tyaglov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.11032 (`arXiv:2406.11032v1`, 2024-06-16); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, and remarks across
Sections 1–3 of `DyachFonsTyagl_SchwarzMatrices.tex` are formalized and verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all declarations isolated inside
`namespace Papers.arxiv_2406_11032`.

- **Covered**: Schwarz matrices `J_n` and `\tilde{J}_n`, three-term recurrence polynomials `P_k`,
  parity splitting `p(z) = Q(z) + q(z)`, resolvent formula, partial-fraction coefficients
  `\alpha_k`, moments `s_m`, Hankel minors `D_m(R)` and `D'_m(R)`, Pascal-matrix factorizations,
  exact `$a$-potent` Schwarz matrix entries `b_k`, uniqueness among Schwarz matrices with
  characteristic polynomial `(z - a)^n`, explicit Jordan chain for `a \ne 0`, linear functional
  `\mathcal{L}_n^a`, Leibniz and Cauchy contour representations, determinantal orthogonal
  polynomials `Q_m = P_m`, squared-norm identities, distributional weight `w_a` and its generalized
  Laguerre inverse Fourier transform, Jacobi polynomial `\widehat{P}_k^{(-n, n)}` and Rodrigues
  representations at `a = 1`, open half-plane zero localization `\mathrm{Re}(z/a) > 0`,
  monic Bessel polynomials `B_k` with Hurwitz stability `\mathrm{Re}(z) < 0` and modified
  Bessel `I_1` inverse Fourier series, and uniform convergence of rescaled polynomials at
  `a = -1/n` to `B_k` as `n \to \infty`.
- **Not included**: Numerical zero-distribution plots in Sections 3.3–3.4 (`Figures 3.1–3.6`, whose
  supporting `.pdf` plot assets are not included in the arXiv source bundle); the analytical zero
  properties discussed in those subsections (open half-plane localization and `a = -1/n` convergence
  to Bessel polynomials) are proved in full.

## Module Structure

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2406_11032.lean` | Root export | Re-exports all eight formalization modules under `Papers.arxiv_2406_11032`. |
| `Papers/arxiv_2406_11032/SchwarzMatrix.lean` | Sections 1–2 (Eqs. (1.1)–(2.3), (2.9)) | `schwarzMatrix`, `schwarzTildeMatrix`, `schwarzRecPoly`, `charpoly_schwarzMatrix_eq_schwarzRecPoly`, `schwarzQPart`, `schwarzqPart`, `schwarzqPart_eq_neg_sum_of_charpoly_eq_X_sub_C_pow`, `b_zero_eq_neg_mul_natCast`, `mul_inv_scalar_sub_schwarzMatrix_zero_zero`, `mul_inv_X_sub_schwarzMatrix_ratFunc_zero_zero`. |
| `Papers/arxiv_2406_11032/MomentsAndSeries.lean` | Section 2 (Theorem 2.1, Remark 2.2) | `alphaCoeff`, `eval_schwarzQBinomPoly_div`, `momentS`, `hasSum_momentS_div_pow`, `momentS_recurrence`, `momentPolyP`, `eval_momentPolyP_two_mul_eq_div_momentS`, `eval_momentPolyP_two_mul_eq_hypergeometric`, `eval_momentPolyP_two_mul_eq_meixnerPollaczekOne`. |
| `Papers/arxiv_2406_11032/HankelMinors.lean` | Section 2 (Lemma 2.3, Remark 2.6) | `schwarzHankelDet`, `det_schwarzHankelMatrix_eq_det_alphaHankelMatrix`, `det_schwarzHankelMatrix_eq_zero_of_gt`, `binomHankelMatrix`, `binomHankelMatrix_eq_diagonal_mul_invFactorialHankel_mul_diagonal_mul_pascalInv`, `det_binomHankelMatrix`. |
| `Papers/arxiv_2406_11032/ExactHankelAndMatrix.lean` | Section 2 (Theorem 2.4, Corollary 2.7) | `schwarzHankelDet_eq`, `schwarzHankelDet_b_k`, `aPotentParam`, `aPotentSchwarzMatrix`, `charpoly_aPotentSchwarzMatrix`, `charpoly_schwarzTildeMatrix`, `eq_aPotentParam_of_charpoly_eq_X_sub_C_pow`, `mulVec_schwarzEigenVec`, `sub_diagonal_mulVec_schwarzGenEigenVec`. |
| `Papers/arxiv_2406_11032/OrthogonalityWeights.lean` | Section 3.2 (Lemma 3.1, Theorem 3.2) | `schwarzPolyFunctional`, `schwarzDiffFunctional`, `schwarzDiffFunctional_eq_circleIntegral`, `schwarzDiffFunctional_inv_sub`, `schwarzPolyFunctional_eq_momentFunctional`, `shiftedSchwarzHankelDet_eq`. |
| `Papers/arxiv_2406_11032/DistributionalWeights.lean` | Section 3.2 (Eqs. (3.7)–(3.16), Theorem 3.3) | `detOrthogPoly`, `detOrthogPoly_eq_schwarzRecPoly`, `isOrthogonalPrefix_schwarzRecPoly`, `schwarzPolyFunctional_schwarzRecPoly_mul_eq_zero`, `schwarzPolyFunctional_schwarzRecPoly_sq_eq_gamma`, `schwarzDistribFunctional`, `hasSum_momentS_invFourier_eq_genLaguerre`, `schwarzDiffFunctional_eq_sum_iteratedDeriv_invFourier`. |
| `Papers/arxiv_2406_11032/BesselPolynomials.lean` | Section 3.3 (monic Bessel polynomials `B_k`) | `besselMonicPoly`, `besselMonicPoly_ode`, `circleIntegral_besselMonicPoly_mul_exp_eq_zero`, `besselSchwarzMatrix`, `charpoly_besselSchwarzMatrix`, `re_lt_zero_of_eval_besselMonicPoly_eq_zero`, `besselInverseFourier_normalized_eq_besselI`. |
| `Papers/arxiv_2406_11032/BesselLikeJacobiPoly.lean` | Sections 3.1, 3.3, 3.4 (Eq. (3.3), half-plane zeroes, `a = -1/n` limit) | `besselLikePoly`, `eval_besselLikePoly_scale`, `besselLikePoly_one_eq_jacobiPoly_comp_neg_X`, `eval_besselLikePoly_one_eq_ordinaryHypergeometric`, `besselLikePoly_one_ode`, `rodrigues_besselLikePoly_one`, `re_div_pos_of_eval_besselLikePoly_eq_zero`, `tendstoUniformlyOn_eval_besselLikePoly_neg_inv`. |
