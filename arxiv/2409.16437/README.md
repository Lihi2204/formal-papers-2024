# Degree Gap of Polynomials of Small Range Sum (`arXiv:2409.16437v1`)

Lean 4 formalization of the preprint *"Degree gap of polynomials of small range sum"* by Ádám Markó
and Gábor Somlai (`arXiv:2409.16437v1`, submitted September 24, 2024;
`main.tex`).

## Source & Attribution

- **Title**: *Degree gap of polynomials of small range sum*
- **Author(s)**: Ádám Markó, Gábor Somlai
- **Copyright**: Copyright © 2024 Ádám Markó, Gábor Somlai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.16437 (`arXiv:2409.16437`, `arXiv:2409.16437v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Polynomial–function identification, projective directions, and range sums**: Identifying
  $\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$ (`ZMod p`) with $\{0, 1, \dots, p - 1\} \subset \mathbb{N}$
  via `ZMod.val`, we formalize the natural evaluation bijections between polynomials of degree at
  most $p - 1$ and functions $\mathbb{F}_p \to \mathbb{F}_p$ / $\mathbb{F}_p \to \{0, \dots, p - 1\}$
  (`main.tex:127-129`), the projective line $\mathrm{PG}(1, p)$ and direction set of subsets
  $S \subseteq \mathbb{F}_p^2$ (`main.tex:181-182`), the integer range sum
  $\sum_{x \in \mathbb{F}_p} (f(x)).\mathrm{val}$ (`main.tex:184`), Somlai's unconditional degree
  lower bound ($f = 1$ or $2 \deg(f) \ge p - 1$ whenever $\sum_{x \in \mathbb{F}_p} f(x) = p$,
  `main.tex:130`), the root lower bound $(p - 3) / 2 \le |A|$ (Lemma 2.1, `main.tex:189-191`), the
  power-sum congruence $\sum_{x \in \mathbb{F}_p} \sum_{n=0}^{p-1} a_n x^n \equiv -a_{p-1} \pmod{p}$
  (Lemma 2.2, `main.tex:194-198`), and the shifted Legendre congruence (Equation (2),
  `main.tex:389`).
- **Character-sum second moments and Pólya–Vinogradov residue counts**: We formalize the exact
  shifted Legendre second-moment identities, the $\frac{1}{2} p^{3 / 2}$ $\ell^1$ character-sum
  bound over subsets $A \subseteq \mathbb{F}_p$ (Theorem 2.3, `main.tex:226-231`), the $p^{2 / 3}$
  tail cardinality bound (Lemma 2.4, `main.tex:333-335`), the multiset $p \sqrt{\sum_j k_j^2}$ bound
  (Proposition 2.5, `main.tex:350-373`), and a self-contained Gauss-sum Pólya–Vinogradov inequality
  establishing Lemma 3.3 ($\ge \frac{p}{80} - \frac{1}{2}\sqrt{p}\log p$ shifted quadratic residues
  in $[9p / 20, 19p / 40]$, `main.tex:481-483`) for all odd primes $p$.
- **Scope of Theorem 1.1 (`main.tex:173-175`)**: Theorem 1.1 in Section 1 states nonexistence of
  degree-$(p + 1) / 2$ range-sum-$p$ polynomials for $p > 32$, whereas the Abstract (`main.tex:123`),
  the Section 3 opening (`main.tex:375`), and the proof conclusion (`main.tex:503`) state and prove
  the result *"for large enough primes"*. As documented in `## Formalization Notes` with compiling
  counterexamples at $p = 37$, the Section 3 multiplicity deduction and final Pólya–Vinogradov
  contradiction close quantitatively for primes $p \ge 10{,}000{,}000$. We prove the Section 3
  nonexistence theorem for all primes $p \ge 10{,}000{,}000$ and deduce the asymptotic prime
  threshold `exists_prime_bound_no_poly_natDegree_half_add_one_rangeSum_eq` covering both sign
  branches $\pm \gamma \pmod{p}$ (`main.tex:409`).
- **Small-prime and $p \equiv 1 \pmod{3}$ constructions (Section 4)**: We verify the
  Lovász–Schrijver degree-$(p - 1) / 2$ examples and their affine inequivalence for $p \ge 5$
  (`main.tex:130`), nonexistence at $p = 3$, the $x^{(p-1)/2} - 1 \mid f \implies \text{rangeSum}(f) > p$
  exclusion for $p \ge 11$ (`main.tex:435`), degree-$(p + 1) / 2$ range-sum-$p$ examples for
  $p \in \{5, 7, 11, 13, 19\}$ (`main.tex:507-514`), and the repaired degree-$2(p - 1) / 3$
  cubic-residue and mixed polynomial families for all primes $p \equiv 1 \pmod{3}$
  (`main.tex:517-523`).

## Module Overview & Theorem Map

All declarations live in `namespace Papers.arxiv_2409_16437` and are re-exported by the top-level
umbrella `Papers/arxiv_2409_16437.lean`:

| Module | Paper Coverage (`main.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2409_16437/RangeSum.lean` | Sec. 1 (`main.tex:127-130`), Sec. 2 (Lemma 2.1, Lemma 2.2, `main.tex:181-203`), Sec. 3 (Eq. (2), `main.tex:377-390`) | `ProjectiveLine`, `directionSet`, `card_projectiveLine`, `directionSet_eq_univ_of_card_gt_prime`, `polyDegLtEquivEval`, `polyDegLtEquivFin`, `rangeSum`, `rootFinset`, `excessMultiset`, `eq_one_or_half_pred_le_natDegree`, `eq_one_or_pred_le_two_mul_natDegree`, `not_dvd_rangeSum_of_natDegree_eq_pred`, `half_sub_three_le_card_rootFinset`, `int_sub_three_le_two_mul_card_rootFinset`, `sum_eval_monomial_sum_modEq_neg_coeff`, `finsetQuadSum_rootFinset_eq_zmod`, `sum_legendreSym_rootFinset_modEq` |
| `Papers/arxiv_2409_16437/CharacterBounds.lean` | Sec. 2 (Theorem 2.3, Lemma 2.4, Proposition 2.5, `main.tex:226-373`) & Sec. 3 (Lemma 3.3, `main.tex:481-483`) | `sum_abs_sum_quadraticChar_le`, `sum_abs_sum_legendreSym_le`, `card_filter_abs_sum_quadraticChar_ge_rpow_le`, `sum_abs_multiset_quadraticChar_le`, `sum_abs_homogeneous_partition_quadraticChar_le`, `shortWindow`, `reflectedWindow`, `card_shortWindow_quadraticChar_sub_eq_one_ge`, `card_shortWindow_isSquare_sub_ge` |
| `Papers/arxiv_2409_16437/DegreeGap.lean` | Abstract (`main.tex:123`), Sec. 1 (Theorem 1.1, `main.tex:173-175`), Sec. 3 (Eq. (3), Lemma 3.1, Lemma 3.2, Corollary 3.4, `main.tex:374-504`) | `exists_normalized_quadSum_congr`, `liftResidual`, `exists_mem_count_ge_card_div_five_and_prime_sub_one_div_ten`, `card_shortWindow_inter_gammaNegP_le`, `card_shortWindow_good_ge`, `not_exists_poly_natDegree_half_add_one_rangeSum_eq`, `exists_prime_bound_no_poly_natDegree_half_add_one_rangeSum_eq` |
| `Papers/arxiv_2409_16437/Examples.lean` | Sec. 1 (`main.tex:130`, `176-178`), Sec. 3 (`main.tex:435`), Sec. 4 (`main.tex:506-523`) | `lovaszSchrijverPoly1`, `lovaszSchrijverPoly2`, `lovaszSchrijverPoly1_comp_linear_ne_lovaszSchrijverPoly2`, `smallPrimePoly5`, `smallPrimePoly7`, `smallPrimePoly11`, `listedPoly13`, `repairedPoly13`, `smallPrimePoly19`, `cubicResiduePoly`, `mixedCubicQuadPoly`, `exists_nontrivial_cubeRoot_and_three_divisors`, `prime_lt_rangeSum_of_X_pow_half_pred_sub_one_dvd` |

## Formalization Notes

Every statement or proof discrepancy encountered in `main.tex` is
recorded below together with compiling `0`-`sorry` Lean 4 counterexamples on the shared paper
carriers and the corresponding repaired theorems.

### 1. Prime Threshold in Theorem 1.1 vs. the Section 3 Proof (`main.tex:174`, `main.tex:449-460`, `main.tex:475`, `main.tex:490`, `main.tex:502-504`)

- **Compiled source location**: `main.tex:173-175` (Theorem 1.1), compared with
  `main.tex:123` (Abstract), `main.tex:375` (Section 3 opening), `main.tex:449-460` (Lemma 3.1),
  `main.tex:475` (Lemma 3.2 proof step), `main.tex:490` (Corollary 3.4), and
  `main.tex:502-504` (Section 3 concluding deduction); also `main.tex:435` (divisibility by
  $x^{(p-1)/2} - 1$).
- **Discrepancy**: Theorem 1.1 (`main.tex:174`) states that if $p > 32$, there is no polynomial $f$
  of degree $(p + 1) / 2$ with $\sum_{x \in \mathbb{F}_p} f(x) = p$, whereas the Abstract
  (`main.tex:123`), Section 3 opening (`main.tex:375`), and proof conclusion (`main.tex:503`) state
  the result asymptotically *"for large enough primes"*. Within Section 3:
  1. In Lemma 3.1 (`main.tex:449-460`), `main.tex:457` asserts
     $\frac{p^2}{2\sqrt{5}} < \frac{p^2}{4} - p^{3/2}$, which fails at $p = 37 > 32$, where an
     explicit multiset $B$ over $\mathbb{Z}/37\mathbb{Z}$ of cardinality $(37 + 1)/2 = 19$ with
     multiplicities $(3, 3, 3, 3, 3, 2, 2)$ satisfies the tight second-moment lower bound while
     every element has multiplicity $\le 3 < |B| / 5 = 3.8$ and $3 < (37 - 1) / 10 = 3.6$.
  2. At `main.tex:490` and `main.tex:502-504`, `shortWindow 37` is the singleton $\{17\}$, so for
     $\beta' = 17$ Corollary 3.4's filtered good-shift set is empty (matching the negative analytic
     lower bound $\frac{37}{80} - \frac{1}{2}\sqrt{37}\log 37 - 21\sqrt{37} < 0$), and for every
     $A \subseteq \mathbb{Z}/37\mathbb{Z}$ the short-window sum satisfies
     $\sum_{\gamma \in \mathrm{shortWindow}(37)} |\mathrm{finsetQuadSum}(A, \gamma)| \le 18 < \frac{1}{2}\cdot 37^{3/2}$,
     so the Section 3 short-window contradiction with Theorem 2.3 cannot occur at $p = 37$.
  3. Two local proof steps in Section 3 are also refined directly on the shared carriers: in Lemma
     3.2's proof (`main.tex:475`), $\gamma \in \Gamma'$ gives
     $\sum_{\alpha \in A} \left(\frac{\alpha - \gamma}{p}\right) \le \frac{1}{2} - \frac{p}{40}$
     (opposite sign to $> \frac{p}{40} - \frac{1}{2}$, so its absolute value is $\ge \frac{p}{40} - \frac{1}{2}$,
     preserving $|\Gamma'| \le 21\sqrt{p}$ for all odd primes $p$); and at `main.tex:435`,
     $x^{(p-1)/2} - 1 \mid f$ forces $\mathrm{rangeSum}(f) > p$ for $p \ge 11$ (whereas at $p = 5$,
     $(X^2 - 1)X$ achieves $\mathrm{rangeSum} = 5$, though `abs_liftResidual_le_prime` establishes
     $|r(\gamma)| \le p$ unconditionally for all odd primes $p$ without needing to exclude this
     case).
- **Lean 4 counterexamples (`Papers/arxiv_2409_16437/DegreeGap.lean` & `Examples.lean`)**:
  - `Papers.arxiv_2409_16437.lemma31_paper_ineq_false_at_37` and
    `Papers.arxiv_2409_16437.exists_multiset_counterexample_lemma31_at_37`: refute `main.tex:457`
    and construct the explicit `Multiset (ZMod 37)` counterexample to `main.tex:449-451` at $p = 37$.
  - `Papers.arxiv_2409_16437.cor34_paper_bound_neg_at_37` and
    `Papers.arxiv_2409_16437.shortWindow_at_37_no_contradiction`: prove on `shortWindow 37`,
    `liftResidual`, and `finsetQuadSum` that Corollary 3.4's good-shift set is empty at $\beta' = 17$
    and that no $A \subseteq \mathbb{Z}/37\mathbb{Z}$ can violate Theorem 2.3 on `shortWindow 37`
    (`main.tex:490`, `main.tex:502-504`).
  - `Papers.arxiv_2409_16437.exists_gammaNegP_neg_finsetQuadSum_at_37`: exhibits explicit
    $A \subseteq \mathbb{Z}/37\mathbb{Z}$, $B$ with $|B| = 19$, and $\gamma \in \mathrm{shortWindow}(37) \cap \Gamma_{-p}$
    with $\mathrm{finsetQuadSum}(A, \gamma) = -1 < \frac{37}{40} - \frac{1}{2}$ (`main.tex:475`).
  - `Papers.arxiv_2409_16437.exists_dvd_X_pow_half_pred_sub_one_rangeSum_eq_five`: shows at
    $p = 5$ that $(X^2 - 1)X$ has degree $3 = (5 + 1)/2$, is divisible by $X^{(5-1)/2} - 1$, and has
    `rangeSum = 5` (`main.tex:435`).
- **Repaired Lean 4 statements (`Papers/arxiv_2409_16437/DegreeGap.lean` & `Examples.lean`)**:
  - `Papers.arxiv_2409_16437.exists_mem_count_ge_card_div_five_and_prime_sub_one_div_ten`: proves
    $k_1 \ge |B| / 5$ and $k_1 \ge (p - 1) / 10$ for all $p \ge 500$.
  - `Papers.arxiv_2409_16437.card_shortWindow_inter_gammaNegP_le` and
    `Papers.arxiv_2409_16437.prime_lt_rangeSum_of_X_pow_half_pred_sub_one_dvd`: prove
    $|\Gamma'| \le 21\sqrt{p}$ for all odd primes $p$ and $\mathrm{rangeSum}(f) > p$ when
    $x^{(p-1)/2} - 1 \mid f$ for all primes $p \ge 11$.
  - `Papers.arxiv_2409_16437.not_exists_poly_natDegree_half_add_one_rangeSum_eq`,
    `Papers.arxiv_2409_16437.not_rangeSum_eq_prime_of_natDegree_eq_half_add_one`, and
    `Papers.arxiv_2409_16437.exists_prime_bound_no_poly_natDegree_half_add_one_rangeSum_eq`: prove
    nonexistence for all primes $p \ge 10{,}000{,}000$ and the asymptotic prime threshold $P_0$.

### 2. Small-Prime Example at $p = 13$ (`main.tex:513`)

- **Compiled source location**: `main.tex:512-513` (Section 4, fourth bullet).
- **Discrepancy**: As an example of a polynomial of degree $(p + 1) / 2 = 7$ over $\mathbb{F}_{13}$
  with range sum $p = 13$, `main.tex:513` prints
  $x(2 - x)(4 - x)(6 - x)(7 - x)(8 - x)(10 - x)$, whose evaluations over $\mathbb{F}_{13}$ sum in
  $\mathbb{Z}$ to $26 = 2p \ne 13$ (and no scalar multiple over $\mathbb{F}_{13}$ has range sum $13$).
- **Lean 4 counterexamples (`Papers/arxiv_2409_16437/Examples.lean`)**:
  - `Papers.arxiv_2409_16437.natDegree_listedPoly13`,
    `Papers.arxiv_2409_16437.rangeSum_listedPoly13`,
    `Papers.arxiv_2409_16437.rangeSum_listedPoly13_ne_thirteen`, and
    `Papers.arxiv_2409_16437.rangeSum_C_mul_listedPoly13_ne_thirteen`.
- **Repaired Lean 4 statements (`Papers/arxiv_2409_16437/Examples.lean`)**:
  - `Papers.arxiv_2409_16437.repairedPoly13`,
    `Papers.arxiv_2409_16437.natDegree_repairedPoly13`, and
    `Papers.arxiv_2409_16437.rangeSum_repairedPoly13`: prove that
    $4x(x - 2)(x - 4)(x - 5)(x - 6)(x - 7)(x - 8) \in \mathbb{F}_{13}[x]$ has degree $7$ and range
    sum $13$.

### 3. Exponent Typo in Degree-$2(p - 1) / 3$ Families for $p = 3k + 1$ (`main.tex:518` & `main.tex:523`; cf. `main.tex:178`)

- **Compiled source location**: `main.tex:518` and `main.tex:523` (cf. `main.tex:178`).
- **Discrepancy**: For primes $p = 3k + 1$ and $\alpha^3 = 1$, `main.tex:518` prints
  $1 + \alpha x^{(p-1)/3} + \alpha^2 x^{(p-1)/3}$, repeating the exponent $(p - 1) / 3$ on the third
  term instead of $2(p - 1) / 3$. At $p = 7$, for every $\alpha \in \mathbb{F}_7$ with
  $\alpha^3 = 1$, this polynomial has degree $\le 2 \ne 4 = 2(7 - 1)/3$ and range sum $21 \ne 7$
  (and no scalar multiple has range sum $7$). Likewise, `main.tex:523` prints
  $(\frac{p+1}{3}\,1 + x^{(p-1)/3} + x^{(p-1)/3}) + \frac{p+1}{2}(x^{(p-1)/2} + 1)$, which at $p = 7$
  gives range sum $14 \ne 7$ literally and $21 \ne 7$ when $\frac{p+1}{3} \equiv 3^{-1} \pmod{p}$ is
  factored across the un-repaired exponent.
- **Lean 4 counterexamples (`Papers/arxiv_2409_16437/Examples.lean`)**:
  - `Papers.arxiv_2409_16437.rangeSum_cubicTypoPoly_seven`,
    `Papers.arxiv_2409_16437.rangeSum_C_mul_cubicTypoPoly_seven_ne`,
    `Papers.arxiv_2409_16437.rangeSum_literalMixedTypo_seven_ne`, and
    `Papers.arxiv_2409_16437.rangeSum_factoredMixedTypo_seven_ne`.
- **Repaired Lean 4 statements (`Papers/arxiv_2409_16437/Examples.lean`)**:
  - `Papers.arxiv_2409_16437.cubicResiduePoly`,
    `Papers.arxiv_2409_16437.natDegree_cubicResiduePoly`,
    `Papers.arxiv_2409_16437.rangeSum_cubicResiduePoly`,
    `Papers.arxiv_2409_16437.rangeSum_C_mul_cubicResiduePoly_of_three_mul_eq_one`,
    `Papers.arxiv_2409_16437.rangeSum_C_mul_cubicResiduePoly_of_three_mul_eq_two`,
    `Papers.arxiv_2409_16437.mixedCubicQuadPoly`,
    `Papers.arxiv_2409_16437.natDegree_mixedCubicQuadPoly`,
    `Papers.arxiv_2409_16437.rangeSum_mixedCubicQuadPoly`,
    `Papers.arxiv_2409_16437.coeff_half_pred_mixedCubicQuadPoly_ne_zero`, and
    `Papers.arxiv_2409_16437.exists_nontrivial_cubeRoot_and_three_divisors`.
