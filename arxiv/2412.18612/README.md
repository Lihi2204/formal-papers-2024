# Multidimensional Degenerate Hybrid Special Polynomials and Appell Sequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Investigating Multidimensional Degenerate Hybrid Special Polynomials and Their Connection to Appell Sequences: Properties and Applications* (`arXiv:2412.18612v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies appear in the compiled LaTeX source `articlee.tex` (`arXiv:2412.18612v1`). Each item below is amended in the Lean 4 formalization, and compiling counterexamples are included for the false identities in Section 3.

1. **Variable index in the generating function exponent (Section 2, Eq. (12); Section 4, Eqs. (52)–(54))**:
   - *Source statement*: The exponent inside $(1+\kappa)^{\xi(\cdots)/\kappa}$ ends with $l_n \xi^{n-1}$, reusing the outer summation index $n$ instead of the dimension parameter $r$.
   - *Clarification & formalization*: Eq. (13) writes the intended $r$-fold product $\prod_{j=1}^r (1+\kappa)^{l_j \xi^j / \kappa}$, which is formalized in `dmhapGenSeries`, `dmhapGenSeries_eq_prod`, and `hasSum_realDmhapEval` (`Defs.lean`), as well as `degHermiteBernoulliGenSeries_eq_prod`, `degHermiteEulerGenSeries_eq_prod`, and `degHermiteGenocchiGenSeries_eq_prod` (`Applications.lean`).

2. **Summation dummy index in Theorem 2.1 (Section 2, Eq. (14))**:
   - *Source statement*: The general summand is typeset as ${}_{\mathbb{H}}\mathbb{A}^{[r]}_n(l_1,\dots,l_r;\kappa) \frac{\xi^m}{m!}$ with $\xi^m / m!$ instead of $\xi^n / n!$.
   - *Formalization*: Formalized with matching index $n$ in `dmhapGenSeries_eq_prod` and `hasSum_realDmhapEval` (`Defs.lean`).

3. **Scaling powers in the multiplicative operator and governing differential equation (Section 2, Theorem 2.2 Eq. (15) and Theorem 2.3 Eq. (26))**:
   - *Source statement*: Eq. (15) writes
     $$\hat{\mathbb{M}} = \left(\frac{l_1}{\kappa} + \frac{\mathbb{A}'(\xi)}{\mathbb{A}(\xi)}\right)\log(1+\kappa) + 2 l_2 \frac{\partial}{\partial l_1} + 3 l_3 \left(\frac{\kappa}{\log(1+\kappa)}\right) \frac{\partial^2}{\partial l_1^2} + \cdots + r l_r \left(\frac{\kappa}{\log(1+\kappa)}\right)^{r-1} \frac{\partial^{r-1}}{\partial l_1^{r-1}},$$
     and Eq. (26) composes this operator with $\partial/\partial l_1$ (up to $\partial^r/\partial l_1^r$ with the same exponent $r-1$). Differentiating the generating series with respect to $\xi$ (as in Eq. (22) in the proof of Theorem 2.2) actually yields $\frac{\mathbb{A}'(\xi)}{\mathbb{A}(\xi)} + \frac{l_1}{\kappa} + \sum_{j=2}^r j \frac{l_j}{\kappa}\xi^{j-1}$; substituting $\xi = \frac{\kappa}{\log(1+\kappa)} \partial_{l_1}$ gives $\frac{\mathbb{A}'(\hat{\mathbb{D}})}{\mathbb{A}(\hat{\mathbb{D}})}$ without a factor of $\log(1+\kappa)$, and gives exponent $j - 2$ (so $r - 2$ on the $r$-th term, matching Eq. (24) in the proof of Theorem 2.2) rather than $r - 1$.
   - *Formalization*: `dmhapMulOp` and `dmhapMulOp_dmhapPoly` (`Operators.lean`) formalize the exact operator with $\frac{\mathbb{A}'}{\mathbb{A}}(\hat{\mathbb{D}})$ and $(\kappa/\log(1+\kappa))^{j-2}$, and `dmhapPoly_differential_eq` proves the resulting differential equation $(\hat{\mathbb{M}}\hat{\mathbb{D}} - n\,\mathrm{id})({}_{\mathbb{H}}\mathbb{A}^{[r]}_n) = 0$.

4. **Omitted Appell symmetry factor and Bernoulli index in Section 3 (Theorems 3.1–3.4, Eqs. (27), (31), (33), (35))**:
   - *Source statement*:
     1. Eq. (27) (Theorem 3.1) and Eq. (33) (Theorem 3.3) assert $\mathcal{I}^n {}_{\mathbb{H}}\mathbb{A}^{[r]}_n(\mathcal{S} l_1, \dots, \mathcal{S}^r l_r; \kappa) = \mathcal{S}^n {}_{\mathbb{H}}\mathbb{A}^{[r]}_n(\mathcal{I} l_1, \dots, \mathcal{I}^r l_r; \kappa)$ for general DMHAP, using a single factor $\mathbb{A}(\xi)$ in Eq. (28) that is not symmetric under exchanging $\mathcal{I}$ and $\mathcal{S}$ after rescaling $\xi$.
     2. Eq. (31) (Theorem 3.2) omits the degenerate Bernoulli factor $\mathcal{B}_m(\kappa)$ arising from $\frac{\mathcal{I}\mathcal{S}\xi}{(1+\kappa)^{\mathcal{I}\xi/\kappa}-1}$ in the generating-function factorization.
     3. Eq. (35) (Theorem 3.4) places $\mathcal{B}_n(\kappa)$ outside the inner $m$-sum rather than $\mathcal{B}_m(\kappa)$ inside the $m$-sum (compare Eq. (38) in the proof of Theorem 3.4), and again uses a single factor $\mathbb{A}(\xi)$.
   - *Counterexamples & formalization*: In `Papers/arxiv-2412.18612/SymmetricIdentities.lean`, `counterexample_thm3_1_unrepaired` disproves Eqs. (27) and (33) for Bernoulli DMHAP at $r = 1, \kappa = 1, n = 1, \mathcal{I} = 2, \mathcal{S} = 3, l_1 = 0$ ($-1 \neq -3/2$), `counterexample_thm3_2_unrepaired` disproves Eq. (31) at the same parameters ($15 \neq 14$), and `counterexample_thm3_4_unrepaired` disproves Eq. (35) at the same parameters ($-21/2 \neq -15$). The true pure degenerate Hermite identities ($\mathbb{A}(\xi) = 1$) are proved in `degHermitePoly_symm` and `degHermitePoly_bernoulli_symm`, and the general DMHAP identities incorporating $\mathbb{A}(\mathcal{I}\xi)\mathbb{A}(\mathcal{S}\xi)$ and $\mathcal{B}_m(\kappa)$ are proved in `dmhapEval_symm` and `dmhapEval_bernoulli_symm`.

5. **Degree subscripts in higher partial derivatives and monomial power in Table 1 (Section 4, Eqs. (41)–(46), and Table 1 Row I)**:
   - *Source statement*: Eqs. (41)–(43) print the subscript of ${}_{\mathbb{H}}\mathbb{A}^{[r]}$ on the left-hand side as $n - 1$ instead of $n - m$ ($m \in \{2, 3, \dots, r\}$), and Eqs. (44)–(46) print $n - 1$ instead of $n - j$ ($j \in \{2, 3, \dots, r\}$). In Table 1 Row I (Bernoulli polynomials), the series representation prints $\mathcal{S}_k(l_1) = \sum_{m=0}^k \binom{k}{m} \mathcal{S}_m \xi^{k-m}$ with $\xi^{k-m}$ instead of $l_1^{k-m}$.
   - *Formalization*: Repaired with the exact shifted degrees $n - m$ and $n - j$ in `iterate_pderiv_zero_dmhapPoly` and `pderiv_dmhapPoly` (`Operators.lean`), and with $l_1^{k-m}$ in `appellPoly_bernoulliPowerSeries` (`Applications.lean`).

## Source & Attribution

- **Title**: *Investigating Multidimensional Degenerate Hybrid Special Polynomials and Their Connection to Appell Sequences: Properties and Applications*
- **Author(s)**: Awatif Muflih Alqahtani, Saleem Yousuf, Shahid Ahmad Wani, Roberto S. Costas-Santos
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2412.18612 (`arXiv:2412.18612v1`); arXiv math.GM (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Module Map

All declarations live in `namespace Papers.arxiv_2412_18612`, built on multivariate polynomials (`MvPolynomial (Fin r) R`), formal power series (`PowerSeries`), real analytic series (`HasSum`), and canonical Bernoulli, Euler, and Genocchi polynomials and numbers:

- **[`Papers/arxiv-2412.18612/Defs.lean`](Papers/arxiv_2412_18612/Defs.lean)**:
  - Defines the real degenerate logarithmic scaling factor $\lambda(\kappa) = \log(1+\kappa)/\kappa$ (`degLogScale`, continuously extended by $1$ at $\kappa = 0$), classical Appell coefficients and polynomials (`appellCoeff`, `appellPoly`, satisfying Eqs. (1)–(2)), $r$-variable degenerate Hermite polynomials (`degHermiteGenSeries`, `degHermitePoly`), and degenerate multidimensional Hermite-based Appell polynomials (DMHAP, `dmhapGenSeries`, `dmhapPoly`, `dmhapEval`, `realDmhapPoly`, `realDmhapEval`).
  - Proves Theorem 2.1 (Eq. (14)), both as an identity of formal exponential generating series (`dmhapGenSeries_eq_prod`), as an explicit binomial convolution (`dmhapPoly_eq_sum_appellCoeff`, `dmhapEval_eq_sum_appellCoeff`), and as an analytic generating function over $\mathbb{R}$ (`hasSum_realDmhapEval`).
- **[`Papers/arxiv-2412.18612/Operators.lean`](Papers/arxiv_2412_18612/Operators.lean)**:
  - Proves the partial differential identities and higher-order PDEs for DMHAP with respect to $l_1, \dots, l_r$ (Section 4, Eqs. (40)–(49)).
  - Defines the derivative operator $\hat{\mathbb{D}} = \lambda^{-1} \partial_{l_1}$ (`dmhapDerivOp`, Eq. (16)) and multiplicative operator $\hat{\mathbb{M}}$ (`dmhapMulOp`, Eq. (15)), proving Theorem 2.2 (`dmhapDerivOp_dmhapPoly_succ`, `dmhapMulOp_dmhapPoly`), the Weyl commutator $[\hat{\mathbb{D}}, \hat{\mathbb{M}}] = \mathrm{id}$ (`weyl_commutator_dmhapPoly`, Eq. (6)), and the governing differential equation in Theorem 2.3 (`dmhapPoly_differential_eq`, Eq. (26)).
  - Proves the initial condition at $(l_1, 0, \dots, 0)$ (Eq. (50)) and the nilpotent operational exponential representation (`dmhapPoly_eq_expNilpotentOp_dmhap1VarPoly`, Eq. (51)).
- **[`Papers/arxiv-2412.18612/SymmetricIdentities.lean`](Papers/arxiv_2412_18612/SymmetricIdentities.lean)**:
  - Defines degenerate falling factorials (`degFallingFactorial`), degenerate power-sum polynomials (`degPowerSumPoly`), Carlitz degenerate Bernoulli numbers (`carlitzDegBernoulli`), and rescaled degenerate Bernoulli numbers (`degBernoulliNumber`).
  - Proves the pure degenerate Hermite scaling symmetry (`degHermitePoly_symm`) and the repaired general DMHAP symmetric identities (`dmhapEval_symm`, `degHermitePoly_bernoulli_symm`, `dmhapEval_bernoulli_symm`, `degHermitePoly_carlitz_symm`) corresponding to Section 3, Theorems 3.1–3.4 (Eqs. (27), (31), (33), (35)), together with compiling counterexamples to the un-repaired source formulas (see `## Formalization Notes`).
- **[`Papers/arxiv-2412.18612/Applications.lean`](Papers/arxiv_2412_18612/Applications.lean)**:
  - Derives the two- and three-variable degenerate Hermite generating functions of Ryoo–Hwang (`degHermite2VarPoly`, `degHermite3VarPoly`, Section 1, Eqs. (10)–(11)).
  - Connects `appellCoeff` and `appellPoly` directly to canonical Bernoulli (`Polynomial.bernoulli`), Euler (`Polynomial.euler`, `eulerNumber`), and Genocchi (`Polynomial.genocchi`, `genocchiNumber`, `PowerSeries.genocchi`) polynomials and numbers (Section 4, Table 1), including their analytic generating series.
  - Defines and proves generating functions, binomial convolutions, and concrete low-degree evaluations for multidimensional degenerate Hermite-based Bernoulli, Euler, and Genocchi polynomials (`degHermiteBernoulliPoly`, `degHermiteEulerPoly`, `degHermiteGenocchiPoly`, Section 4, Eqs. (52)–(54)).
- **[`Papers/arxiv-2412.18612.lean`](Papers/arxiv_2412_18612/)**:
  - Top-level umbrella module re-exporting all four leaf modules.

## Scope

Every theorem, lemma, and counterexample in this formalization is proved unconditionally from the definitions using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms. Several display equations in `arXiv:2412.18612v1` contain typographical or omitted-factor discrepancies documented in `## Formalization Notes`; in each case the Lean modules prove the mathematically sound statement and, for Section 3's symmetric identities, also include explicit disproofs of the literal printed statements.
