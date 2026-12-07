# Finding Squares in a Product involving Squares (`arXiv:2411.00012v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line numbers and equation labels below refer to the compiled LaTeX source
`main.tex` (`arXiv:2411.00012v2`).

1. **Principal-branch domain guard in Eq. (4) (`lines 120–121`) and intermediate inequality in Theorem 1 (`line 140`)**
   - **Note**: Eq. (4) writes the formal identity $\arctan u + \arctan v = \arctan((u + v) / (1 - u v))$
     without stating the principal-branch domain condition $u v < 1$ (`Real.arctan_add`). On
     $(-\pi / 2, \pi / 2)$, this hypothesis is required
     (`Papers.arxiv_2411_00012.arctan_two_add_arctan_two_ne`), whereas it holds for $u = 1 / a, v = 1 / b$
     whenever $a, b \ge 1$ satisfy $1 < a b$
     (`Papers.arxiv_2411_00012.arctan_one_div_add_arctan_one_div`).
   - In the first case $p^2 \mid (k^2 + 1)$ ($1 \le k \le n$) of Theorem 1 (`line 140`), divisibility
     gives the non-strict bound $p^2 \le k^2 + 1 \le n^2 + 1 < (2 n)^2$, which suffices for $p < 2 n$
     (`Papers.arxiv_2411_00012.lt_two_mul_of_prime_sq_dvd_sqPlusOneProd`).

2. **Prime $p = 2$ case in Theorem 8 (`lines 195–197`)**
   - **Source statement**: *"For any prime $p$, each interval of length $p^j$ contains two solutions
     to the congruence $x^2 \equiv 1 \pmod{p^j}$."*
   - **Note**: The statement omits the hypothesis that $p$ is odd ($p \ne 2$, and $j \ge 1$). For $p = 2$,
     the congruence $x^2 \equiv 1 \pmod{2^j}$ has $1$ solution in $[0, 2^j)$ when $j = 1$ and $4$
     solutions when $j \ge 3$ (while the proof at `line 211` divides by $2 x_0$ modulo $p$ using
     $\gcd(2 x_0, p) = 1$, which requires $p \ne 2$).
   - **Counterexamples in Lean**:
     `Papers.arxiv_2411_00012.card_Ico_sq_modEq_one_two_pow_one`,
     `Papers.arxiv_2411_00012.card_Ico_sq_modEq_one_two_pow_three`, and
     `Papers.arxiv_2411_00012.not_forall_prime_card_Ico_sq_modEq_one_eq_two`
     (`Papers/arxiv_2411_00012/ValuationBounds.lean`).
   - **Amended formalization**: Restricting to odd primes (`p ≠ 2`) and `1 ≤ j`, each half-open
     interval of length $p^j$ contains exactly $2$ solutions to $x^2 \equiv 1 \pmod{p^j}$
     (`Papers.arxiv_2411_00012.card_Ico_sq_modEq_one_eq_two`), and for every prime
     $p \equiv 1 \pmod 4$ and $j \ge 1$, each half-open interval of length $p^j$ contains exactly
     $2$ solutions to $p^j \mid x^2 + 1$
     (`Papers.arxiv_2411_00012.card_Ico_dvd_sq_add_one_eq_two`).

3. **Upper summation limit in Lemma 9 (`lines 218–221`, Eq. (24))**
   - **Source statement**: For $p \equiv 1 \pmod 4$,
     $$\frac{1}{2}\alpha_p - \beta_p \le \sum_{j \le \log n / \log p} \left(\left\lceil \frac{n}{p^j} \right\rceil - \left\lfloor \frac{n}{p^j} \right\rfloor\right) + \sum_{\log n / \log p < j \le \log(n^2 + 1) / p} \left\lceil \frac{n}{p^j} \right\rceil.$$
   - **Note**: The upper summation limit in the second sum is written as $\log(n^2 + 1) / p$
     rather than $\log(n^2 + 1) / \log p$ (the proof at `lines 233–236` uses $\log(n^2 + 1) / \log p$).
     Because $p > \log p$ for every prime $p \ge 2$, the truncated limit omits terms with
     $\log(n^2 + 1) / p < j \le \log(n^2 + 1) / \log p$.
   - **Counterexamples in Lean**: At $(n, p) = (2, 5)$ with $5 \equiv 1 \pmod 4$,
     $\frac{1}{2}\alpha_5 - \beta_5 = \frac{1}{2}$ while the stated right-hand side evaluates to
     $0$ (`Papers.arxiv_2411_00012.erratum_alpha_beta_first_bounds_two_five`); likewise at
     $(n, p) = (4, 17)$ with $17 \equiv 1 \pmod 4$, $\frac{1}{2}\alpha_{17} - \beta_{17} = \frac{1}{2} > 0$
     (`Papers.arxiv_2411_00012.erratum_alpha_beta_first_bounds_four_seventeen`).
   - **Amended formalization**: Using the upper bound $\log(n^2 + 1) / \log p$ in the second sum
     yields the valid bound
     `Papers.arxiv_2411_00012.half_padicValNat_sqPlusOneProd_sub_factorial_le_sum`
     (`Papers/arxiv_2411_00012/ValuationBounds.lean`).

4. **Standing squareness hypothesis in Theorem 16 (`lines 277–288`, Eq. (38)) and Lemma 19 (`lines 350–380`, Eq. (62))**
   - **Note**: In the source paper, Theorem 16 (Eq. (38)) and Lemma 19 (Eq. (62)) are stated inside
     the proof-by-contradiction framework of Theorem 2, where $n \ge 1$ and $P_n$ is assumed to be
     a perfect square. Without `IsSquare (sqPlusOneProd n)`, Eq. (38) fails (sharpness witness at
     $n = 11$: `Papers.arxiv_2411_00012.sharpness_sum_padicValNat_factorial_mul_log_eleven`).
   - **Amended formalization**: Both `hn : 1 ≤ n` and `hsq : IsSquare (sqPlusOneProd n)` are made
     explicit in `Papers.arxiv_2411_00012.sum_padicValNat_factorial_mul_log_not_mod_four_eq_one_lt`,
     `Papers.arxiv_2411_00012.sum_padicValNat_factorial_mul_log_not_mod_four_eq_one_le`, and
     `Papers.arxiv_2411_00012.sub_one_mul_sum_log_div_pred_not_mod_four_eq_one_lt`
     (`Papers/arxiv_2411_00012/AnalyticBounds.lean`).

5. **Standing squareness hypothesis and asymptotic/explicit bound adjustments in Theorem 27 (`lines 431–451`, Eq. (74))**
   - **Note**: Theorem 27 states $\sum_{p \le n,\, p \not\equiv 1 \pmod 4} \frac{\log p}{p - 1} < 4 + \frac{\log 2}{4}$
     unconditionally. Without `IsSquare (sqPlusOneProd n)`, this bound fails for all $n \ge 1831$
     (`Papers.arxiv_2411_00012.four_add_log_two_div_four_lt_sumLogDivPredNotModFourOne_of_ge_1831`);
     moreover, the asymptotic Prime Number Theorem argument (Eqs. (75)–(79)) yields an upper bound
     of $4 + \frac{\log 2}{4} + \delta$ for any $\delta > 0$ and sufficiently large $n$.
   - **Amended formalization**: Under `IsSquare (sqPlusOneProd n)`, the formalization proves both
     the asymptotic `+ δ` bound
     (`Papers.arxiv_2411_00012.exists_sumLogDivPredNotModFourOne_lt_four_add_log_two_div_four_add`)
     and the explicit upper bound $\sum_{p \le n,\, p \not\equiv 1 \pmod 4} \frac{\log p}{p - 1} < \frac{55}{10}$
     for all $n \ge 100$ (`Papers.arxiv_2411_00012.sumLogDivPredNotModFourOne_lt_of_isSquare_of_ge`),
     which is paired with the prime-witness lower bound for $n \ge 28663$
     (`Papers.arxiv_2411_00012.fifty_five_div_ten_lt_sumLogDivPredNotModFourOne_of_ge_28663`) and
     interval elimination on $4 \le n \le 28730$
     (`Papers.arxiv_2411_00012.not_isSquare_sqPlusOneProd_of_four_le_le_28730`).

## Source & Attribution

- **Title**: *Finding Squares in a Product involving Squares* (arXiv metadata title: *Finding Squares in a Product of Squares*)
- **Author(s)**: Thang Pang Ern
- **Copyright**: Copyright © 2024 Thang Pang Ern (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.00012 (`arXiv:2411.00012v2`); arXiv `math.NT` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

Complete formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Thang Pang Ern, *Finding Squares in a Product involving Squares*
(`arXiv:2411.00012v2`, `main.tex`), following Cilleruelo's proof
that $P_n = \prod_{k=1}^n (k^2 + 1)$ is never a perfect square for $n > 3$ and that
$(b, n) = (10, 3)$ is the unique positive integer solution to $\prod_{k=1}^n (k^2 + 1) = b^2$.

Every theorem, lemma, proposition, corollary, definition, and computational verification in the
compiled source is formalized inside `namespace Papers.arxiv_2411_00012`, with formalization notes
documented and repaired with explicit counterexamples in `## Formalization Notes`.

## Module Structure & Source Mapping

- [`Papers/arxiv-2411.00012.lean`](Papers/arxiv_2411_00012/): top-level umbrella importing all six
  submodules.
- [`Papers/arxiv-2411.00012/GaussianProduct.lean`](Papers/arxiv_2411_00012/GaussianProduct.lean) (Sections 1 & 2a,
  `lines 59–170`):
  - Core definitions `sqPlusOneProd`, `gaussShiftProd`, `invArctanSum`, and the Euclidean
    $n$-square row vertices `squareRowBottom`, `squareRowTopRight` in `EuclideanSpace ℝ (Fin 2)`.
  - Three-square and $n$-square Euclidean angle identities (`angle_squareRow`,
    `sum_angle_squareRow`, `three_square_angle_gamma`, `three_square_angle_sum`), complex-argument
    identities for $\prod_{k=1}^n (k + i)$ (`arg_gaussShiftProd_three`, `sum_arg_natCast_add_I`,
    `coe_angle_arg_gaussShiftProd`), divergence of $\sum_{k=1}^\infty \arctan(1/k)$
    (`tendsto_invArctanSum_atTop`, `not_summable_arctan_one_div`), and the arctangent addition
    formula (`arctan_one_div_add_arctan_one_div`).
  - Gaussian-norm reduction to $P_n = b^2$ (`exists_pos_sq_sqPlusOneProd_of_re_eq_zero`,
    `isSquare_sqPlusOneProd_of_re_eq_zero`, `isSquare_sqPlusOneProd_three`), the 2017 CWMI
    prime-square bound $p^2 \mid P_n \implies p < 2n$ (`lt_two_mul_of_prime_sq_dvd_sqPlusOneProd`),
    the logarithmic comparison with $(n!)^2$ (`factorial_sq_lt_sqPlusOneProd`,
    `sum_padicValNat_factorial_mul_log_lt`), and $v_2(P_n) = \lceil n / 2 \rceil$
    (`padicValNat_two_sqPlusOneProd_eq_ceil_div_two`).
- [`Papers/arxiv-2411.00012/ValuationBounds.lean`](Papers/arxiv_2411_00012/ValuationBounds.lean) (Sections 2b & 3a,
  `lines 171–259, 289–349`):
  - Legendre symbol characterization (`legendreSym_eq_ite`, `legendreSym_three_cases`), quadratic
    reciprocity (`legendreSym_mul_symm_of_odd_primes`), and the $p \equiv 1 \pmod 4$ divisibility
    criterion (`mod_four_eq_one_of_odd_prime_dvd_sq_add_one`,
    `mod_four_eq_one_of_odd_prime_dvd_sqPlusOneProd`,
    `padicValNat_sqPlusOneProd_eq_zero_of_mod_four_ne_one`).
  - Hensel lifting and exact solution counts in residue intervals of length $p^j$
    (`card_Ico_sq_modEq_one_eq_two`, `card_Ico_dvd_sq_add_one_eq_two`,
    `card_Icc_dvd_sq_add_one_le_two_mul_ceil`), together with $p = 2$ counterexamples
    (`card_Ico_sq_modEq_one_two_pow_one`, `not_forall_prime_card_Ico_sq_modEq_one_eq_two`).
  - Layer-cake valuation sums (`padicValNat_sqPlusOneProd_eq_sum`, `padicValNat_factorial_eq_sum`),
    counterexamples to the `/ p` denominator typo in Lemma 9
    (`erratum_alpha_beta_first_bounds_two_five`, `erratum_alpha_beta_first_bounds_four_seventeen`),
    amended bound (`half_padicValNat_sqPlusOneProd_sub_factorial_le_sum`), ceiling-minus-floor
    lemma (`ceil_sub_floor_eq_ite`), $\frac{1}{2}\alpha_p - \beta_p \le \log(n^2 + 1)/\log p$
    (`half_padicValNat_sqPlusOneProd_sub_factorial_le_log_div`), and the Section 3 valuation
    bounds (`padicValNat_sqPlusOneProd_le_two_of_gt`,
    `sub_div_sub_one_sub_log_div_le_padicValNat_factorial`,
    `sub_one_div_sub_one_sub_log_sq_add_one_le_padicValNat_factorial`).
- [`Papers/arxiv-2411.00012/AnalyticBounds.lean`](Papers/arxiv_2411_00012/AnalyticBounds.lean) (Section 3b,
  `lines 260–492`):
  - Prime Number Theorem consequences (`tendsto_primeCounting_div_div_log`,
    `isEquivalent_primeCounting_div_log`, `exists_primeCounting_lt_one_add_mul_div_log`), strict
    Bertrand's postulate (`exists_prime_lt_and_lt_two_mul`), the $n = 11$ sharpness example for
    the standing squareness assumption in Eq. (38)
    (`sharpness_sum_padicValNat_factorial_mul_log_eleven`), and the inequality under squareness
    (`sum_padicValNat_factorial_mul_log_not_mod_four_eq_one_lt`).
  - Combined prime-sum inequality (`sub_one_mul_sum_log_div_pred_not_mod_four_eq_one_lt`),
    Chebyshev $\vartheta$ and $\psi$ bounds (`theta_le_psi`, `theta_le_primeCounting_mul_log`,
    `sum_Ioo_prime_log_le_theta_two_mul_sub_one`), asymptotic upper bound
    $\limsup \sum_{p \le n,\, p \not\equiv 1 \pmod 4} \frac{\log p}{p - 1} \le 4 + \frac{\log 2}{4}$
    (`exists_sumLogDivPredNotModFourOne_lt_four_add_log_two_div_four_add`), and explicit bound
    $< \frac{55}{10}$ for $n \ge 100$ (`sumLogDivPredNotModFourOne_lt_of_isSquare_of_ge`).
  - Mertens-type estimate $\sum_{p \le n} \frac{\log p}{p - 1} = \log n + O(1)$
    (`sumLogDivPred_sub_mertensFirstSum_isBigO`, `sumLogDivPred_sub_log_isBigO`), divergence of
    $\sum_{p \le n} \frac{\log p}{p - 1}$ (`tendsto_sumLogDivPred_atTop`,
    `not_summable_prime_log_div_pred`), and divergence of the harmonic series
    (`tendsto_harmonic_sum_atTop`, `not_summable_one_div_natCast`).
- [`Papers/arxiv-2411.00012/PrimeWitnessSmall.lean`](Papers/arxiv_2411_00012/PrimeWitnessSmall.lean) (Section 3c,
  `lines 452–457`, Eq. (80)):
  - Universe-polymorphic balanced binary witness trees (`BinTree`) and verified lower bounds
    `four_add_log_two_div_four_lt_sumLogDivPredNotModFourOne_of_ge_1831` and
    `rat_41732_lt_sumLogDivPredNotModFourOne_of_ge_1831` for all $n \ge 1831$.
- [`Papers/arxiv-2411.00012/PrimeWitnessLarge.lean`](Papers/arxiv_2411_00012/PrimeWitnessLarge.lean):
  - Verified prime-witness lower bound
    `fifty_five_div_ten_lt_sumLogDivPredNotModFourOne_of_ge_28663` and non-squareness for all
    $n \ge 28663$ (`not_isSquare_sqPlusOneProd_of_ge_28663`).
- [`Papers/arxiv-2411.00012/MainTheorem.lean`](Papers/arxiv_2411_00012/MainTheorem.lean) (Sections 1 & 3c,
  `lines 127–130, 144–148, 494–502`):
  - Single-prime odd-valuation criterion (`padicValNat_sqPlusOneProd_eq_one_of_prime_eq_sq_add_one`,
    `not_isSquare_sqPlusOneProd_of_prime_eq_sq_add_one`) and finite interval elimination for
    $4 \le n \le 1830$ (`not_isSquare_sqPlusOneProd_of_four_le_le_1830`) and $4 \le n \le 28730$
    (`not_isSquare_sqPlusOneProd_of_four_le_le_28730`).
  - Headline theorems: `not_isSquare_sqPlusOneProd` ($P_n$ is not a square for $n > 3$),
    `isSquare_sqPlusOneProd_iff`, `sqPlusOneProd_eq_sq_iff` and
    `existsUnique_pos_sqPlusOneProd_eq_sq` ($(b, n) = (10, 3)$ is the unique positive integer
    solution to Eq. (7)), and `gaussShiftProd_re_eq_zero_iff`.
