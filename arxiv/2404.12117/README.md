# Formalization of `arXiv:2404.12117`

## Formalization Notes

The notes below record two minor statement discrepancies identified in the compiled LaTeX source
`LGConjV5.tex` (`arXiv:2404.12117`, Alexander P. Mangerel,
*On a Goldbach-type problem for the Liouville function*, *International Mathematics Research
Notices*, DOI `10.1093/imrn/rnae149`), together with Lean 4 counterexamples and repaired
statements.

---

### 1. Boundary divisor $d = 1$ in Lemma 2.1

- **Source location**: `LGConjV5.tex`, line 190 (Lemma 2.1).
- **Source statement**: *"Moreover, if $|\mathcal{L}_\lambda(N)| = N - 1$ then
  $\mathcal{L}_\lambda(d) = \lambda(d - 1)(d - 1)$ and $\lambda(N - 1) = \lambda(d - 1)$ for all
  $d \mid N$."*
- **Note**: For the trivial divisor $d = 1$ of $N$, the argument $d - 1 = 0$ lies outside
  the domain $\mathbb{Z}_{\ge 1}$ of the Liouville function $\lambda$. Moreover, no extension
  $f : \mathbb{N} \to \mathbb{Z}$ agreeing with $\lambda$ on positive integers can satisfy
  $f(N - 1) = f(d - 1)$ at $d = 1$ for all $N \ge 2$ with $|\mathcal{L}_\lambda(N)| = N - 1$,
  because $N = 2$ (where $|\mathcal{L}_\lambda(2)| = 1 = 2 - 1$) forces
  $f(0) = \lambda(1) = 1$, whereas $N = 3$ (where $|\mathcal{L}_\lambda(3)| = 2 = 3 - 1$)
  forces $f(0) = \lambda(2) = -1$. In the proof (line 210), specializing to $n = km$ with
  $1 \le k < d$ implicitly requires $d > 1$, and all downstream uses apply the identity to
  divisors $d = p \ge 2$.
- **Formalized counterexamples** (`Papers/arxiv_2404_12117/Basic.lean`):
  - `Papers.arxiv_2404_12117.exists_dvd_liouville_sub_one_ne`: concrete witness at $N = 3$,
    $d = 1$ ($\lambda(2) = -1 \ne 0 = \lambda(0)$).
  - `Papers.arxiv_2404_12117.not_exists_extension_liouville_sub_one_eq`: proves that no
    extension $f : \mathbb{N} \to \mathbb{Z}$ of $\lambda$ to $0$ makes the identity hold at
    $d = 1$ for all $N \ge 2$ satisfying $|\mathcal{L}_\lambda(N)| = N - 1$.
- **Formalized statement**: `Papers.arxiv_2404_12117.liouville_sub_one_eq_of_dvd` includes the
  hypothesis `1 < d`. (The other claims of Lemma 2.1, namely
  `abs_liouvilleConvSum_lt_of_dvd`, `abs_liouvilleConvSum_dvd_eq`, and
  `liouvilleConvSum_dvd_eq`, hold for all $d \mid N$ including $d = 1$.)

---

### 2. Exponent slip in Remark 3

- **Source location**: `LGConjV5.tex`, lines 448--453 (Remark 3).
- **Source statement**: Combining Tatuzawa's lower bound
  $L(1, \chi_p) \ge \frac{3\delta}{5 p^\delta}$ at $\delta = 1 / 12$ (giving
  $L(1, \chi_p) \ge \frac{1}{20 p^{1/12}}$) with Proposition 2.6
  ($L(1, \chi_p) \le C_1 (\log p) / p^{1/6}$), the remark writes
  $$p^{1/6} \le 20 C_1 \log p = 120 C_1 \log(p^{1/6})$$
  and concludes $p < \max\{p_1, e^{12}, (120 C_1)^{12}\}$ for $p \ne \tilde{p}$.
- **Note**: Multiplying $\frac{1}{20 p^{1/12}} \le \frac{C_1 \log p}{p^{1/6}}$ by
  $20 p^{1/6}$ gives $p^{1/6 - 1/12} = p^{1/12} \le 20 C_1 \log p = 240 C_1 \log(p^{1/12})$
  rather than $p^{1/6} \le 20 C_1 \log p$. Setting $w := p^{1/12}$ and applying
  $\log w < w^{1/2}$ then yields $w^{1/2} < 240 C_1$, i.e.
  $p < \max\{p_1, e^{12}, (240 C_1)^{24}\}$. This remark is not used in the proof of
  Theorem 1.2.
- **Formalized counterexample** (`Papers/arxiv_2404_12117/Main.lean`):
  - `Papers.arxiv_2404_12117.exists_prime_counterexample_rem_STBd_exponent`: constructs a
    prime $p \in (2^{84}, 2^{85}]$ (via Bertrand's postulate) satisfying $p \ge e^{12}$ and
    $\frac{1}{20 p^{1/12}} \le \frac{C_1 \log p}{p^{1/6}}$ for $C_1 = 1$, yet both
    $p^{1/6} > 20 C_1 \log p$ and $p > \max\{1, e^{12}, (120 C_1)^{12}\}$.
- **Formalized statement**: `Papers.arxiv_2404_12117.lt_pow_twentyfour_of_div_rpow_le` establishes
  the general real-analytic deduction $p < (12 C_1 / c)^{24}$ from
  $c / p^{1/12} \le C_1 (\log p) / p^{1/6}$ (yielding $p < (240 C_1)^{24}$ when $c = 1 / 20$), and
  `Papers.arxiv_2404_12117.exists_atMostOne_exceptional_prime_lt_tatuzawa_bound` /
  `Papers.arxiv_2404_12117.exists_atMostOne_exceptional_prime_lt_of_ge` prove the unconditional
  effective one-exception bound at $\delta = 1 / 12$ using
  `PaperLib.NumberTheory.ClassFieldHecke.TatuzawaBound`.

## Source & Attribution

- **Title**: *On a Goldbach-Type Problem for the Liouville Function*
- **Author(s)**: Alexander P. Mangerel
- **Copyright**: Copyright © 2024 Alexander P. Mangerel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.12117 (`arXiv:2404.12117`); DOI: https://doi.org/10.1093/imrn/rnae149; International Mathematics Research Notices
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization proves every definition, lemma, proposition, corollary, and theorem of
`LGConjV5.tex` (`arXiv:2404.12117`, lines 1–896 up to
`\end{document}`) unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero additional axioms.

The headline result (`Papers.arxiv_2404_12117.exists_abs_liouvilleConvSum_lt`, Theorem 1.2)
establishes that for the Liouville function $\lambda$
(`ArithmeticFunction.liouville`), there exists $N_0 \in \mathbb{N}$ such that every integer
$N \ge N_0$ satisfies
$$\left|\sum_{1 \le n < N} \lambda(n)\lambda(N - n)\right| < N - 1.$$

Two minor statement discrepancies in the compiled source are documented with Lean counterexamples
and amended statements in `## Formalization Notes`: the exclusion of the trivial divisor $d = 1$ in
the endpoint sign equality $\lambda(N - 1) = \lambda(d - 1)$ of Lemma 2.1,
and the exponent $p^{1/12} \le 20 C_1 \log p$ (yielding $p < \max\{p_1, e^{12}, (240 C_1)^{24}\}$)
in Remark 3.

## Reusable Library Contributions

- `PaperLib.NumberTheory.LSeries.WeylSubconvexity`: establishes the classical Weyl–Hardy–Littlewood
  subconvexity bound on the critical line,
  $\|\zeta(1/2 + it)\| \le C (|t| + 2)^{1/6} \log(|t| + 2)$ for all $t \in \mathbb{R}$, proved under
  standard Lean axioms via Weyl–van der Corput differencing, van der Corput's $(1/2, 1/2)$ bound,
  Kusmin–Landau estimates, and the order-3 Euler–Maclaurin representation.
- `PaperLib.NumberTheory.ClassFieldHecke.TatuzawaBound`: establishes an explicit, effective
  Tatuzawa-type one-exception lower bound `tatuzawaConst δ / |D|^δ ≤ Re L(1, χ_D)` for
  `δ ∈ (0, 1 / 2]` (with `tatuzawaConst δ = δ^3 exp(-1900)`), proved unconditionally under standard
  Lean axioms via explicit reciprocal gamma bounds, the Siegel–Lang disk bound, and the biquadratic
  compositum factorization.

## Paper Correspondence Table

| Source Item (`LGConjV5.tex`) | Lean Declaration (`namespace Papers.arxiv_2404_12117`) | Module |
|:--- |:--- |:--- |
| Problem 1.1 (L95–102) | `liouvilleConvSum`, `abs_liouvilleConvSum_le_sub_one` | `Basic.lean` |
| Theorem 1.2 (L115–118) | `exists_abs_liouvilleConvSum_lt` | `Main.lean` |
| Remark 2 (L164–181) | `sum_one_sub_liouville_mul_eq` | `Basic.lean` |
| Equation (2) (L167–169) | `exists_liouville_neg_one_pair_of_convSum_lt` | `Basic.lean` |
| Lemma 2.1 (L188–191) | `abs_liouvilleConvSum_lt_of_dvd`, `abs_liouvilleConvSum_dvd_eq`, `liouvilleConvSum_dvd_eq`, `liouville_sub_one_eq_of_dvd` | `Basic.lean` |
| Equation (3) (L233–235) | `abs_liouvilleConvSum_eq_iff`, `liouville_mul_sub_eq_of_abs_liouvilleConvSum_eq` | `Basic.lean` |
| Lemma 2.2 (L255–262) | `liouville_add_of_odd`, `liouville_two_mul_add_of_modEq_three`, `liouville_two_mul_sub_of_modEq_three` | `ExpSum.lean` |
| Lemma 2.3 (L294–303) | `liouvilleExpSum_three_mul_and_two_mul`, `liouvilleExpSum_three_pow`, `liouvilleExpSum_two_pow` | `ExpSum.lean` |
| Proposition 2.4 (L367–372) | `liouvilleExpSum_mul_of_lt` | `Dilation.lean` |
| Lemma 2.5 (L377–380) | `liouville_eq_legendreSym_of_primitiveRoot`, `liouville_eq_legendreSym_of_abs_liouvilleConvSum_eq` | `LegendreAgreement.lean` |
| Proposition 2.6 (L436–442) | `exists_LFunction_one_re_le_of_abs_liouvilleConvSum_eq`, `exists_norm_LFunction_one_le_of_abs_liouvilleConvSum_eq` | `LinnikVinogradov.lean` |
| Remark 3 (L443–456) | `lt_pow_twentyfour_of_div_rpow_le`, `exists_atMostOne_exceptional_prime_lt_tatuzawa_bound`, `exists_atMostOne_exceptional_prime_lt_of_ge`, `exists_prime_counterexample_rem_STBd_exponent` | `Main.lean` |
| Lemma 2.7 (L467–473) | `exists_smoothedConvSum_legendreChar_sub_LFunction_le`, `exists_abs_smoothedConvSum_legendreSym_sub_LFunction_re_le` | `LinnikVinogradov.lean` |
| Lemma 2.8 (L553–555) | `liouville_eq_legendreSym_of_abs_liouvilleConvSum_pow_eq`, `legendreSym_prime_eq_neg_one_of_abs_liouvilleConvSum_pow_eq` | `LegendreAgreement.lean` |
| Corollary 2.9 (L591–597) | `exists_prime_pow_exponent_bound` | `Main.lean` |
| Lemma 3.1 & Equation (10) (L671–683) | `psiR_dvd`, `psiR_fst_eq_fract`, `psiR_mem_iterSet`, `psiR_liouville_add`, `psiR_liouville_mul_eq` | `Dilation.lean` |
| Definition 1 (signature) (L742–747) | `ValidChain`, `IsSignature`, `signature`, `isSignature_signature`, `isSignature_unique` | `Dilation.lean` |
| Lemma 3.2 (L748–761) | `liouville_mul_eq_prod_signature` | `Dilation.lean` |
| Lemma 3.3 (L808–814) | `liouville_mod_eq_mul_of_dilation` | `ExpSum.lean` |

## Proof Note on Corollary 2.9

The source proves Corollary 2.9 by applying Heath-Brown's version of Linnik's
theorem to locate a prime $q \equiv 1 \pmod p$ with $q < c p^{5.5}$. In `Main.lean`,
`exists_prime_pow_exponent_bound` proves the exact statement of Corollary 2.9
unconditionally under standard Lean axioms by combining Lemma 2.8
(`liouville_eq_legendreSym_of_abs_liouvilleConvSum_pow_eq`) with the Dirichlet hyperbola bound for
$1 * \chi_p$ (`CharEstimates.lean`) and the effective quadratic class-number lower bound
$L(1, \chi_p) \ge c_0 / \sqrt{p}$ (`CharEstimates.lean`), which in fact shows $k \le 1$ (hence
$k \le 5$) for all primes $p \ge p_3$ and $k \le L$ for all primes $p < p_3$, with completely
effective constants $p_3, L$.
