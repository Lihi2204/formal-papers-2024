# Prime Values of Bivariate Polynomials without Constant Terms: A Recursive Algorithm

Formalization in Lean 4 of K. Lakshmanan's preprint *Prime Values of Bivariate Polynomials without Constant Terms: A Recursive Algorithm* (`arXiv:2405.10519`).

## Formalization Notes

The notes below record verified mathematical statement discrepancies encountered when formalizing K. Lakshmanan, *Prime Values of Bivariate Polynomials without Constant Terms: A Recursive Algorithm* (`arXiv:2405.10519`, compiled source `main.tex`). Every witness polynomial below lies in `MvPolynomial (Fin 2) ℕ` (non-negative integer coefficients) with `MvPolynomial.constantCoeff f = 0`, or in `Polynomial ℕ` with `f.eval 0 = 0`, and satisfies all positivity assumptions stated in the paper.

### 1. Coordinate-Projection Exceptions in Section 4 ($\gcd(a, b) > 1$, Lemma 3(1), Theorem 2, Theorem 3)

- **Source locations (`arXiv:2405.10519`)**:
  - Section 4, unnumbered implication (line 145): $\gcd(a, b) > 1 \implies f(a, b)$ is not prime.
  - Section 4, Theorem 2 (lines 173–187).
  - Section 4, univariate Theorem 3 (lines 204–211).
  - Section 4.1, Lemma 3(1) (line 222): $f(f(a, b), f(a, b))$ is not prime.
- **Note**: None of these statements excludes the single-variable coordinate projections $f(x, y) = x$, $f(x, y) = y$ (or $f(x) = x$ in the univariate theorem), which satisfy `constantCoeff = 0`, $f \neq 0$, and non-negative integer coefficients:
  1. For $f(x, y) = x$ and $a = b = 2$, $\gcd(2, 2) = 2 > 1$, yet $f(2, 2) = 2$ is prime (`witness_one_lt_gcd_prime_X0`, `not_not_prime_of_one_lt_gcd` in `ErrataWitnesses.lean`).
  2. For $f(x, y) = x$ and $(a, b) = (2, 1)$, $f(f(2, 1), f(2, 1)) = f(2, 2) = 2$ is prime (`witness_comp_diag_prime_X0`, `not_not_prime_bivarEval_comp_diag`).
  3. For $f(x, y) = x$, $f(1, 1) = 1$ and $f(2, 2) = 2$, so the only tuple $(a, b, c, d, x, y) \in \mathbb{Z}_{>0}^6$ satisfying $x + f(a, b) \le 2$ and $y + f(c, d) \le 2$ has $a = c = x = 1$, where $f(a, b) = f(c, d) = f(x, y) = 1$ is non-prime; hence $f(x, y) = x$ satisfies all hypotheses of Theorem 2 yet attains the prime $f(2, 1) = 2$ (`satisfiesBivarObstruction_X0`, `representsPrime_X0`; symmetrically `satisfiesBivarObstruction_X1`, `representsPrime_X1`). Likewise $f(x) = x$ satisfies the hypotheses of Theorem 3 while $f(2) = 2$ is prime (`satisfiesUnivObstruction_X`, `univRepresentsPrime_X`).
- **Amended statements**: Excluding `f ≠ MvPolynomial.X 0`, `f ≠ MvPolynomial.X 1` (and `f ≠ Polynomial.X`) makes all four results true (`not_prime_of_one_lt_gcd`, `not_prime_bivarEval_comp_diag` in `Basic.lean`; `not_representsPrime_of_satisfiesBivarObstruction`, `not_univRepresentsPrime_of_satisfiesUnivObstruction` in `MainTheorem.lean`).

### 2. Proof Gap in Theorem 2 (Section 4.1, lines 270–288)

- **Source location (`arXiv:2405.10519`)**: Section 4.1, Proof of Theorem 2 (lines 270–288).
- **Note**: The source proof assumes $f(x', y')$ is prime for some $x', y' > f(2, 2)$, decomposes $x' = x + f(a, b)$ and $y' = y + f(c, d)$, and then applies the theorem's hypothesis—which is quantified only over $x', y' \le f(2, 2)$—to $(a, b, c, d, x, y)$ with $x', y' > f(2, 2)$, without handling primes with $x' \le f(2, 2)$ or $y' \le f(2, 2)$ either.
- **Formalization repair**: Whenever $f(0, 0) = 0$ and $f \neq 0, X_0, X_1$, the inequality $2 f(1, 1) \le f(2, 2)$ (`two_mul_bivarEval_one_one_le_two_two`) implies $f(1, 1) \ge 2$ (otherwise $f = X_0^i X_1^j$ with $i + j \ge 2$ violates the hypothesis at $(1, 1, 1, 1, 2, 1)$ or $(1, 1, 1, 1, 1, 2)$) and shows $f(1, 1)$ is composite. Reducing arbitrary $(X, Y) \in \mathbb{Z}_{>0}^2$ modulo $m = f(1, 1)$ to $(x_0, y_0) \in \{1, \dots, m\}^2$ gives $x_0 + f(1, 1) \le f(2, 2)$ and $y_0 + f(1, 1) \le f(2, 2)$, yielding a prime $p \mid \gcd(m, f(x_0, y_0))$ such that $p \mid f(X, Y)$ and $p < m \le f(X, Y)$ (`not_prime_of_satisfiesBivarObstruction`).

### 3. Minimal Recursive Obstruction Hypothesis (Section 4, Remark 1, lines 191–198)

- **Source location (`arXiv:2405.10519`)**: Section 4, Remark 1 (Minimal Recursive Obstruction Hypothesis, lines 191–198).
- **Note**: Stated as an open conjecture for prime-free bivariate polynomials with non-negative coefficients and no constant term. In fact:
  1. For $f = 0$, $f(2, 2) = 0$ leaves the range $0 < x', y' \le f(2, 2)$ empty, so the existential condition fails (`not_minimalObstruction_zero` in `MainTheorem.lean`).
  2. For every nonzero polynomial $f \neq 0$ representing no primes, taking $a = b = c = d = x = y = 1$ gives $x' = y' = 1 + f(1, 1) \le 2 f(1, 1) \le f(2, 2)$ and non-prime common value $f(1, 1)$, so the minimal obstruction condition holds unconditionally (`minimalObstruction_of_not_representsPrime`).

### 4. Non-Primality of $f(x, f(x, 0))$ (Section 4.1, Lemma 3(2), line 223)

- **Source location (`arXiv:2405.10519`)**: Section 4.1, Lemma 3(2) (line 223).
- **Note**: At $x = 1$, $f(1, f(1, 0))$ can be prime even for nonlinear two-variable polynomials distinct from $X_0$ and $X_1$, e.g., $f(x, y) = x^2 + y$ gives $f(1, f(1, 0)) = f(1, 1) = 2$ (`witness_comp_zero_prime_sq_add`, `not_not_prime_bivarEval_comp_zero_of_ne_proj` in `ErrataWitnesses.lean`). For $f(x, y) = x$, $f(2, f(2, 0)) = 2$ is also prime (`witness_comp_zero_prime_X0`, `not_not_prime_bivarEval_comp_zero_of_two_le`).
- **Formalized statement**: Adding `f ≠ MvPolynomial.X 0` and `2 ≤ x` makes the statement true (`not_prime_bivarEval_comp_zero` in `Basic.lean`).

### 5. Converse Shift Divisibility (Section 4.1, Lemma 4(3) & Corollary 1(3), lines 238, 250–252)

- **Source locations (`arXiv:2405.10519`)**: Section 4.1, Lemma 4 part 3 (line 238) and Corollary 1 part 3 (lines 250–252).
- **Note**: $f(x, y + a) = f(x, y) + a \cdot k(x, y, a)$ implies $e \mid a \cdot k(x, y, a)$ when $e \mid f(x, y + a)$ and $e \mid f(x, y)$, which does not imply $e \mid a$ when $\gcd(e, k(x, y, a)) > 1$. For $f(x, y) = x + y^2$, $e = 3$, $x = 2$, $y = 1$, $a = 1$, we have $f(2, 1 + 1) = 6$ and $f(2, 1) = 3$, both divisible by $3$, yet $3 \nmid 1$ (`witness_shift_dvd_nat`, `not_dvd_of_dvd_shift_nat`); similarly over $\mathbb{Z}$ at $(x, y, a) = (2, 2, 1)$, $3 \mid f(2, 2 - 1) = 3$ and $3 \mid f(2, 2) = 6$, yet $3 \nmid -1$ (`witness_shift_dvd_int`, `not_dvd_of_dvd_sub_int`).

### 6. Shifted Primality Consequences (Section 4.1, Corollary 2(1)–(3), lines 257–259)

- **Source location (`arXiv:2405.10519`)**: Section 4.1, Corollary 2, parts 1, 2, and 3 (lines 257–259).
- **Discrepancies**:
  1. **Part 1** (*If any of $f(x, y + f(x, b))$, $f(x, y)$, or $f(x, b)$ is prime, then the three values are pairwise coprime*): For $f(x, y) = x^2 + y^2$, $x = 1$, $y = 1$, $b = 3$, $f(1, 1) = 2$ is prime while $f(1, 3) = 10$ and $f(1, 1 + 10) = 122$ share factor $2$ (`witness_cor_m_part1_eval_prime`, `not_cor_m_part1_of_eval_prime`; symmetrically when $f(1, 1) = 2$ is the inner term `witness_cor_m_part1_inner_prime`). Even when $f(x, y + f(x, b))$ is prime, the conclusion fails for $f(x, y) = x$ at $(x, y, b) = (2, 1, 1)$ where all three values equal $2$ (`witness_cor_m_part1_shift_prime`, `not_cor_m_part1_of_shift_prime`).
  2. **Part 2** (*If $f(x, y + f(a, b))$ is prime, then either $\gcd(f(x, y), f(a, b)) = 1$ or $f(x, y) = f(a, b)$ is prime; if $y = x$, then $\gcd(b, y) = 1$*):
     - First clause fails for $f(x, y) = x$ at $(x, y, a, b) = (2, 1, 4, 1)$, where $f(2, 1 + 4) = 2$ is prime, $\gcd(f(2, 1), f(4, 1)) = \gcd(2, 4) = 2 \neq 1$, and $2 \neq 4$ (`witness_cor_m_part2_first_clause`, `not_cor_m_part2_first_clause`). Adding `f(x, y) < f(x, y + f(a, b))` makes $\gcd(f(x, y), f(a, b)) = 1$ hold (`gcd_eq_one_of_prime_shift_of_lt` in `Basic.lean`).
     - Second clause ($y = x \implies \gcd(b, y) = 1$) fails even for $f(x, y) = x + y$ at $(x, y, a, b) = (2, 2, 1, 2)$, where $f(2, 2 + f(1, 2)) = 7$ is prime and $y = x = 2$, yet $\gcd(2, 2) = 2 \neq 1$ (`witness_cor_m_part2_gcd_b_y`, `not_cor_m_part2_gcd_b_y`).
  3. **Part 3** (*If $f(x, b + f(x, b))$ is prime, then $f(x, b)$ must be prime*): Fails when $f(x, b) = 1$; for $f(x, y) = xy$ and $(x, b) = (1, 1)$, $f(1, 1 + f(1, 1)) = f(1, 2) = 2$ is prime while $f(1, 1) = 1$ is not prime (`witness_cor_m_part3`, `not_cor_m_part3`). Adding `2 ≤ bivarEval f x b` repairs the statement (`prime_of_prime_self_shift_of_two_le` in `Basic.lean`).

### 7. Example 1 Condition Description (Section 6.1, line 357)

- **Source location (`arXiv:2405.10519`)**: Section 6.1 (Example 1, $f(x, y) = x^2 + y^2 + xy$, line 357).
- **Note**: Line 357 states that "the recursive condition in Theorem 2 is satisfied" for $f(x, y) = x^2 + y^2 + xy$. In fact, $f$ attains primes (`f(1, 2) = 7` and `f(1, 1) = 3`, `representsPrime_sq_add_sq_add_mul`) and *violates* the obstruction condition of Theorem 2 (already at $(a, b, c, d, x, y) = (1, 1, 1, 1, 1, 1)$ since $1 + f(1, 1) = 4 \le 12 = f(2, 2)$ and $f(1, 1) = 3$ is prime; `not_satisfiesBivarObstruction_sq_add_sq_add_mul` in `MainTheorem.lean`).

## Source & Attribution

- **Title**: *Prime Values of Bivariate Polynomials without Constant Terms: A Recursive Algorithm*
- **Author(s)**: K. Lakshmanan
- **Copyright**: Copyright © 2024–2025 K. Lakshmanan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.10519 (`arXiv:2405.10519`); arXiv math.NT (2024; updated 2025-05-27)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, lemmas, theorems, corollaries, examples, and comparisons with Bouniakowsky's (Bunyakovsky's) conjecture in `arXiv:2405.10519` (Sections 3–7; Sections 1–2 and 8–10 are background prose, open questions, and concluding remarks) are formalized and proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound` only; zero custom axioms and zero `sorry`).

Bivariate polynomials with non-negative integer coefficients and no constant term are represented directly via `MvPolynomial (Fin 2) ℕ` under `MvPolynomial.constantCoeff f = 0`, and univariate specializations via `Polynomial ℕ` connected to `Polynomial.IsBunyakovsky` and `Polynomial.HasInfinitelyManyPrimeValues`.

Several Section 4 statements and one Section 6.1 remark contain boundary omissions or unguarded converses (such as coordinate projections $f(x, y) = x, y$ and $f(x) = x$, or part 3 of Lemma 4), and the proof of Theorem 2 is replaced by a complete modular argument modulo $f(1, 1)$; every discrepancy and amended theorem is documented in `## Formalization Notes` with explicit machine-checked counterexamples.

## Section-to-Module Mapping

| Paper Section | Topic | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 3 | Evaluation, $S_f$, prime representability | `Papers/arxiv_2405_10519/Basic.lean` | `bivarEval`, `bivarEvalZ`, `valueSet`, `RepresentsPrime`, `UnivRepresentsPrime` |
| Section 4 | Positivity (Lemma 1), infinitude (Lemma 2), $\gcd > 1$, Eq. (1), Theorem 1 | `Papers/arxiv_2405_10519/Basic.lean` | `bivarEval_pos_of_ne_zero`, `infinite_valueSet`, `not_prime_of_one_lt_gcd`, `gcd_eq_one_of_gcd_eval_eq_one`, `infinite_nonprime_bivarEval` |
| Section 4 | Theorem 2, Remark 1, Theorem 3 | `Papers/arxiv_2405_10519/MainTheorem.lean` | `SatisfiesBivarObstruction`, `not_representsPrime_of_satisfiesBivarObstruction`, `SatisfiesMinimalObstruction`, `minimalObstruction_of_not_representsPrime`, `SatisfiesUnivObstruction`, `not_univRepresentsPrime_of_satisfiesUnivObstruction` |
| Section 4.1 | Self-compositions (Lemma 3), shift divisibility (Lemma 4, Corollary 1), shifted primality (Corollary 2) | `Papers/arxiv_2405_10519/Basic.lean` | `not_prime_bivarEval_comp_diag`, `not_prime_bivarEval_comp_zero`, `dvd_bivarEval_of_dvd_shift`, `dvd_shift_of_dvd_bivarEval`, `dvd_bivarEvalZ_of_dvd_sub`, `dvd_bivarEvalZ_sub_of_dvd`, `gcd_eq_one_of_prime_shift_of_lt`, `prime_of_prime_self_shift_of_two_le`, `cor_m_part4` |
| Section 5 | Finite obstruction check algorithm | `Papers/arxiv_2405_10519/MainTheorem.lean` | `satisfiesBivarObstruction_iff_bounded`, `bivarObstructionCheck`, `bivarObstructionCheckList`, `univObstructionCheckList` |
| Section 6 | Case studies ($x^2 + y^2 + xy$, $4xy$, $(x+y)^2$) | `Papers/arxiv_2405_10519/MainTheorem.lean` | `representsPrime_sq_add_sq_add_mul`, `satisfiesBivarObstruction_four_mul_X0_mul_X1`, `not_representsPrime_four_mul_X0_mul_X1`, `not_representsPrime_add_sq`, `not_satisfiesBivarObstruction_add_sq`, `satisfiesMinimalObstruction_add_sq` |
| Section 7 | Univariate embedding, $g(x, 1)$ specialization, Bouniakowsky comparison | `Papers/arxiv_2405_10519/MainTheorem.lean` | `embedVar0`, `specializeAtOne`, `not_isBunyakovsky_of_eval_zero_of_ne_X`, `comparison_bunyakovsky_of_satisfiesUnivObstruction`, `comparison_four_mul_X`, `comparison_sq_add_three_mul_X`, `univRepresentsPrime_X_mul_X_add_one` |
| Sections 4, 6 | Machine-checked counterexamples for unguarded statements | `Papers/arxiv_2405_10519/ErrataWitnesses.lean` | `not_not_prime_of_one_lt_gcd`, `not_not_prime_bivarEval_comp_diag`, `not_dvd_of_dvd_shift_nat`, `not_cor_m_part1_of_eval_prime`, `not_cor_m_part2_gcd_b_y`, `not_cor_m_part3` |
| Top-level | Umbrella re-export | `Papers/arxiv_2405_10519.lean` | Re-exports `Basic`, `ErrataWitnesses`, `MainTheorem` |
