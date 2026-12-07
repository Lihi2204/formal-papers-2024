# Identities and Generating Functions of Products of Generalized Fibonacci numbers, Catalan and Harmonic Numbers (`arXiv:2406.02937v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vladimir V. Kruchinin and Maria Y. Perminova, *"Identities and Generating
Functions of Products of Generalized Fibonacci numbers, Catalan and Harmonic Numbers"*
(`arXiv:2406.02937v1`). All definitions, propositions, theorems, corollaries, analytic series
evaluations, and specializations in the paper are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2406_02937`.

## Module Map

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2406_02937/Defs.lean` | Section 1 (`main.tex:90-265`) | Generalized Fibonacci (`genFib`, `genFibTruncZ`, `genFibZ`) and Lucas (`genLucas`, `genLucasZ`) sequences via canonical `LucasSequence.lucasU`/`lucasV`, generating power series (`genFibSeries`, `genLucasSeries`), Table 1 OEIS specializations (`Nat.fib`, `Nat.lucas`, `Nat.pell`, `Nat.pellLucas`, `Nat.jacobsthal`, `Nat.jacobsthalLucas`), Equation (2) (`genFib_succ_add`, `genFib_add_of_pos`, `genFibZ_add`), and **Propositions 1–4** on `ℕ` and `ℤ` |
| `Papers/arxiv_2406_02937/ConvolutionIdentity.lean` | Section 2 (`main.tex:266-395`) | Sequence self-convolution (`seqConv`), **Theorem 5** (`seqConv_mul_genFib`), constant-sequence specialization, generalized Fibonacci self-convolution (`disc_mul_genFibConv_of_pos`, `genFibConv_eq_div`, `genFibConv_eq_div_genFibZ`), Hoggatt/Pell/Jacobsthal weighted sums (polynomial-ring and field division forms), symmetric triangle identities (Pascal, squared binomial, Eulerian numbers of the first kind `Nat.eulerianNumber`), and formal power series factorization $A(X) = B(X) C(X)$ (`convGenFibSeries_eq_mul`) |
| `Papers/arxiv_2406_02937/HarmonicGeneratingFunctions.lean` | Section 3 (`main.tex:396-479`) | Reciprocal sequence (`recipSeq`), partial-fraction harmonic convolution (`seqConv_recipSeq_of_pos`), harmonic-Fibonacci-Lucas convolution (`two_div_mul_harmonic_mul_genFib`), formal power series $U_1, \dots, U_6$, differential-rational generating series identities (`two_mul_one_sub_mul_harmGenFibSuccSeries`, `two_mul_one_sub_mul_harmGenFibSeries`), and real logarithmic closed-form functions (`U1ClosedForm`–`U5ClosedForm`, including `U4ClosedFormLiteral` vs. `U4ClosedForm`) with evaluations at $x = 1/2$ (`U5ClosedForm_half_one_one`) and $x = 1/3$ (`U5ClosedForm_third_two_one`) |
| `Papers/arxiv_2406_02937/CatalanGeneratingFunctions.lean` | Section 4 (`main.tex:480-582`) | Catalan self-convolution (`seqConv_catalan`), Catalan-Fibonacci-Lucas convolution (`catalan_succ_mul_genFib_add_two_mul`), formal power series $V_1, \dots, V_4$, **Corollary 6** (`catGenFibSuccSeries_eq_one_add_X_mul`, `V2ClosedForm_eq_one_sub_inv_V1ClosedForm`), **Corollary 7** (`catGenLucasSuccSeries_eq_add`, `catGenFibSeries_eq_sub_div`, `V3ClosedForm_eq_sub_div`), and radical evaluations at $x = 1/8$ (`V3ClosedForm_eighth_one_one`) and $x = 1/16$ (`V3ClosedForm_sixteenth_two_one`) |
| `Papers/arxiv_2406_02937/Multisections.lean` | Subsection 4.1 & Section 5 (`main.tex:583-744`) | **Proposition 8** (`one_sub_mul_multisectionGenFibSeries`), Equation (16) (`one_sub_mul_multisectionGenLucasSeries`), $j = 0$ reparametrization (`genFib_mul_eq_mul_genFib`), general multisection decompositions (`genFib_mul_add_eq_multisection_basis`, `genLucas_mul_add_eq_multisection_basis`), all four multisection product generating series identities (`harmMultisectionGenFibSeries_eq`, `catMultisectionGenFibSeries_eq`, `harmMultisectionGenLucasSeries_eq`, `catMultisectionGenLucasSeries_eq`), and concrete Pell/Jacobsthal examples |
| `Papers/arxiv_2406_02937/HarmonicAnalytic.lean` | Sections 1, 3 & 4.1 (`main.tex:105-115, 411-478, 666-697`) | Real roots (`genFibRootPos`, `genFibRootNeg`) and Binet formulas, Section 1 `HasSum` identities (`hasSum_genFibSeries`, `hasSum_genLucasSeries`), Section 3 `HasSum` generating function identities for $U_1, \dots, U_6$ (`hasSum_harmGenFibSuccSeries`, `not_hasSum_U4ClosedFormLiteral`, `hasSum_harmGenFibSeries`, `hasSum_harmGenFibShiftSeries`), infinite series evaluations at $x = 1/2$ (`hasSum_harmonic_mul_fib_div_two_pow`) and $x = 1/3$ (`hasSum_harmonic_mul_pell_div_three_pow`), and Subsection 4.1 harmonic multisection `HasSum` evaluations including Examples 1 and 3 |
| `Papers/arxiv_2406_02937/CatalanAnalytic.lean` | Sections 4 & 4.1 (`main.tex:494-581, 670-700`) | Complex Catalan generating series on $\|z\| < 1/4$ (`catalanEvalC`), Section 4 `HasSum` generating function identities for $V_1, \dots, V_4$ (`hasSum_catGenLucasSuccSeries`, `hasSum_catGenFibSuccSeries`, `not_hasSum_catGenFib_add_two_V1`, `hasSum_catGenFibSeries`, `hasSum_catGenFibShiftSeries`), infinite series evaluations at $x = 1/8$ (`hasSum_catalan_mul_fib_div_eight_pow`) and $x = 1/16$ (`hasSum_catalan_mul_pell_div_sixteen_pow`), and Subsection 4.1 Catalan multisection `HasSum` evaluations including Examples 2 and 4 |
| `Papers/arxiv_2406_02937.lean` | Umbrella | Re-exports all modules of `Papers.arxiv_2406_02937` |

## Statement Inventory

| Paper Item | Location in `main.tex` | Lean Declaration(s) in `Papers.arxiv_2406_02937` |
| :--- | :--- | :--- |
| Equation (1) | Lines 94–115 | `genFib`, `genLucas`, `genFibTruncZ`, `one_sub_mul_genFibSeries`, `one_sub_mul_genLucasSeries`, `hasSum_genFibSeries`, `hasSum_genLucasSeries` |
| Equation (2) | Lines 117–119 | `genFib_succ_add`, `genFib_add_of_pos`, `genFibZ_add` |
| **Proposition 1** (Eq. (3)) & Eq. (4) | Lines 148–187 | `two_mul_genFib_add`, `two_mul_genFibZ_add`, `genFib_two_mul` |
| **Proposition 2** (Eq. (5)) | Lines 189–216 | `genFib_mul_sub_genFib_mul`, `genFibZ_mul_sub_genFibZ_mul` |
| **Proposition 3** (Eq. (6)) | Lines 219–250 | `genFib_mul_add_two_add`, `genFib_mul_add_of_two_le`, `genFibZ_mul_add` |
| **Proposition 4** (Eq. (7)) | Lines 252–264 | `genFib_add_mul_sub_genFib_mul_add`, `genFibZ_add_mul_sub_genFibZ_mul_add` |
| **Theorem 5** (Eq. (8)) | Lines 275–325 | `seqConv_mul_genFib`, `genFib_mul_sum_of_symm`, `convGenFibSeries_eq_mul` |
| Equation (9) & Section 2 sums | Lines 327–379 | `disc_mul_genFibConv_of_pos`, `genFibConv_eq_div`, `genFibConv_eq_div_genFibZ`, `sum_fib_mul_fib_eq_div`, `sum_fib_sq_mul_lucas_mul_fib_eq_div`, `sum_pell_sq_mul_pellLucas_mul_pell_eq_div`, `sum_jacobsthal_sq_mul_jacobsthalLucas_mul_jacobsthal_eq_div`, `two_pow_mul_genFib_eq_sum_choose`, `centralBinom_mul_genFib_eq_sum_choose_sq`, `factorial_succ_mul_genFib_eq_sum_eulerianNumber` |
| Section 3 harmonic generating functions $U_1, \dots, U_6$ (Eq. (10)) | Lines 396–479 | `seqConv_recipSeq_of_pos`, `two_div_mul_harmonic_mul_genFib`, `two_mul_one_sub_mul_harmGenFibSuccSeries`, `two_mul_one_sub_mul_harmGenFibSeries`, `harmGenFibShiftSeries_eq`, `hasSum_genLucasDivSeries`, `hasSum_genFibDivSeries`, `hasSum_harmConvGenFibSeries`, `hasSum_harmGenFibSuccSeries`, `hasSum_harmGenFibSeries`, `hasSum_harmGenFibShiftSeries`, `hasSum_harmonic_mul_fib_div_two_pow`, `hasSum_harmonic_mul_pell_div_three_pow` |
| Equation (11) & Eq. (12) | Lines 486–500 | `catalan_succ_mul_genFib_add_two_mul`, `hasSum_catGenFibSuccSeries` |
| **Corollary 6** (Eq. (13)) | Lines 505–529 | `catGenFibSuccSeries_eq_one_add_X_mul`, `V2ClosedForm_eq_one_sub_inv_V1ClosedForm`, `hasSum_catGenLucasSuccSeries` |
| **Corollary 7** & Eq. (14) | Lines 531–581 | `catGenLucasSuccSeries_eq_add`, `catGenFibSeries_eq_sub_div`, `V3ClosedForm_eq_sub_div`, `hasSum_catGenFibSeries`, `hasSum_catGenFibShiftSeries`, `hasSum_catalan_mul_fib_div_eight_pow`, `hasSum_catalan_mul_pell_div_sixteen_pow` |
| **Proposition 8** (Eq. (15)) & Eq. (16) | Lines 586–618 | `one_sub_mul_multisectionGenFibSeries`, `one_sub_mul_multisectionGenLucasSeries` |
| Subsection 4.1 multisection product generating functions | Lines 620–700 | `genFib_mul_eq_mul_genFib`, `genFib_mul_add_eq_multisection_basis`, `genLucas_mul_add_eq_multisection_basis`, `harmMultisectionGenFibSeries_eq`, `catMultisectionGenFibSeries_eq`, `harmMultisectionGenLucasSeries_eq`, `catMultisectionGenLucasSeries_eq`, `hasSum_harmMultisectionGenFibSeries`, `hasSum_harmMultisectionGenLucasSeries`, `hasSum_catMultisectionGenFibSeries`, `hasSum_catMultisectionGenLucasSeries`, `hasSum_example1_harmMultisectionGenFib`, `hasSum_example2_catMultisectionGenFib`, `hasSum_example3_harmMultisectionGenLucas`, `hasSum_example4_catMultisectionGenLucas_repaired` |

## Formalization Notes

All numbered propositions, theorems, and corollaries in `arXiv:2406.02937v1` hold and are formalized together with their analytic series evaluations and downstream results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Several minor, locally repairable typographical discrepancies in display expressions of `main.tex` were identified, disproved in their literal misprinted form by counterexamples, and proved in repaired form:

1. **Substitution $m = n$ in the $r(n) = 1$ specialization of Theorem 5 (`main.tex:333`, `arXiv:2406.02937v1`)**:
   - **Compiled display**: Setting $m = n$ in $(n + 1) F(k n + 2 m) = \sum_{i=0}^n L(k i + m) F(k(n - i) + m)$ (`main.tex:329`), the display at `main.tex:333` writes $(n + 1) F((k + 1) n)$ on the left-hand side.
   - **Counterexample**: At $a = 1, b = 1, k = 1, n = 1$, $(1 + 1) F_{1,1}(2) = 2 \ne 4 = L_{1,1}(1) F_{1,1}(2) + L_{1,1}(2) F_{1,1}(1)$ (`Papers.arxiv_2406_02937.not_natCast_succ_mul_genFib_add_one_mul`).
   - **Sharp repair**: $k n + 2 n = (k + 2) n$, giving $(n + 1) F((k + 2) n) = \sum_{i=0}^n L(k i + n) F(k(n - i) + n)$ (`Papers.arxiv_2406_02937.natCast_succ_mul_genFib_add_two_mul`).

2. **Index of $F_{1,1}$ in the background citation of Hoggatt's Fibonacci self-convolution (`main.tex:345`, `arXiv:2406.02937v1`)**:
   - **Compiled display**: `main.tex:345` writes $\frac{1}{5}\left((n - 1) F_{1,1}(n) + (n + 1) F_{1,1}(n - 1)\right)$, while Equation (9) (`main.tex:349`) and `main.tex:353` both write $F(n + 1)$ as the first factor.
   - **Counterexample**: At $n = 2$, $5 \sum_{i=0}^2 F_{1,1}(i) F_{1,1}(2 - i) = 5 \ne 4 = (2 - 1) F_{1,1}(2) + (2 + 1) F_{1,1}(1)$ (`Papers.arxiv_2406_02937.not_five_mul_sum_fib_mul_fib_typo`).
   - **Sharp repair**: With $F_{1,1}(n + 1)$, $\sum_{i=0}^n F_{1,1}(i) F_{1,1}(n - i) = \frac{1}{5}((n - 1) F_{1,1}(n + 1) + (n + 1) F_{1,1}(n - 1))$ for all $n \ge 1$ (`Papers.arxiv_2406_02937.five_mul_sum_fib_mul_fib` and `Papers.arxiv_2406_02937.sum_fib_mul_fib_eq_div`).

3. **Integrand / derivative clarification for $U_3(x, a, b)$ (`main.tex:423`, `arXiv:2406.02937v1`)**:
   - **Compiled display**: `main.tex:423` writes $\int \frac{2 - a x}{1 - a x - b x^2} \, dx = -\log(1 - a x - b x^2)$. The generating series $U_3(x, a, b) = \sum_{n=1}^\infty \frac{L_{a,b}(n)}{n} x^n$ satisfies $x U_3'(x, a, b) = L(x) - 2 = \frac{2 - a x}{1 - a x - b x^2} - 2 = \frac{a x + 2 b x^2}{1 - a x - b x^2}$, so $U_3'(x, a, b) = \frac{a + 2 b x}{1 - a x - b x^2}$ (`Papers.arxiv_2406_02937.hasDerivAt_U3ClosedForm`) and the closed form $-\log(1 - a x - b x^2)$ itself is exact (`Papers.arxiv_2406_02937.hasSum_genLucasDivSeries`).

4. **Leading sign in the closed-form display for $U_4(x, a, b)$ (`main.tex:438-440`, `arXiv:2406.02937v1`)**:
   - **Compiled display**: Differentiating $U_1(x, a, b) = U_2(x, a, b) U_3(x, a, b)$ via $U_4 = \frac{1}{2} U_1'$ (`main.tex:435`), `main.tex:438-440` omits the overall minus sign coming from $U_3(x, a, b) = -\log(1 - a x - b x^2)$ and $U_2(x, a, b) = -\frac{1}{\sqrt{a^2 + 4 b}} \log\left(\frac{2 - \sqrt{a^2 + 4 b}\,x - a x}{2 + \sqrt{a^2 + 4 b}\,x - a x}\right)$ (whereas the subsequent $U_5(x, a, b)$ display at `main.tex:451-452` restores the leading minus sign).
   - **Counterexample**: At $a = 1, b = 1, x = 1 / 4$, $\sum_{n=0}^\infty H(n) F_{1,1}(n + 1) (1 / 4)^n > 0$ while `U4ClosedFormLiteral (1 / 4) 1 1 < 0` (`Papers.arxiv_2406_02937.not_hasSum_U4ClosedFormLiteral`).
   - **Sharp repair**: With the leading minus sign restored in `Papers.arxiv_2406_02937.U4ClosedForm`, $\sum_{n=0}^\infty H(n) F_{a,b}(n + 1) x^n = U_4(x, a, b)$ (`Papers.arxiv_2406_02937.hasSum_harmGenFibSuccSeries`).

5. **Swapped $U_4$ and $U_5$ labels in Equation (10) (`main.tex:477`, repeated in Conclusion item 4 at `main.tex:721`, `arXiv:2406.02937v1`)**:
   - **Compiled display**: From $H(n) F(n + j + 1) = F(j + 1) H(n) F(n + 1) + b F(j) H(n) F(n)$ (`main.tex:473`), Equation (10) (`main.tex:477`)—and similarly Conclusion item 4 (`main.tex:721`)—writes $U_6(x, a, b) = F(j + 1) U_5(x, a, b) + b F(j) U_4(x, a, b)$, swapping $U_4$ (the generating series of $H(n) F(n + 1)$) and $U_5$ (the generating series of $H(n) F(n)$); Section 4.1 (`main.tex:666, 678`) and Section 5 (`main.tex:736, 740`) place $U_4$ on the shifted factor and $U_5$ on the unshifted factor.
   - **Counterexample**: At $a = 2, b = 1, j = 1, n = 1$, $[X^1] U_6 = 5 \ne 4 = [X^1](F_{2,1}(2) U_5 + F_{2,1}(1) U_4)$ (`Papers.arxiv_2406_02937.not_harmGenFibShiftSeries_eq_swapped`).
   - **Sharp repair**: $U_6(X, a, b, j) = F(j + 1) U_4(X, a, b) + b F(j) U_5(X, a, b)$ (`Papers.arxiv_2406_02937.harmGenFibShiftSeries_eq` and `Papers.arxiv_2406_02937.hasSum_harmGenFibShiftSeries`).

6. **Index $p(n + 1)$ in the Barry–Mwafise recurrence (`main.tex:495, 499`, `arXiv:2406.02937v1`)**:
   - **Compiled display**: For $p(n) = [x^n] \frac{1}{1 - a x - b x^2} = F_{a,b}(n + 1)$, Equation (12) (`main.tex:495`) writes $C(n) p(n + 1) = [x^n] V_1(x, a, b)$, which would mean $C(n) F_{a,b}(n + 2)$, whereas the closed form $V_1(x, a, b)$ and Corollary 6 (`main.tex:508, 519`) use $C(n) F_{a,b}(n + 1) = C(n) p(n)$.
   - **Counterexample**: At $a = 1, b = 1, x = 1 / 16$, $\sum_{n=0}^\infty C(n) F_{1,1}(n + 2) (1 / 16)^n \ne V_1(1 / 16, 1, 1)$ (`Papers.arxiv_2406_02937.not_hasSum_catGenFib_add_two_V1`).
   - **Sharp repair**: $\sum_{n=0}^\infty C(n) F_{a,b}(n + 1) x^n = V_1(x, a, b)$ (`Papers.arxiv_2406_02937.hasSum_catGenFibSuccSeries`).

7. **Sign of $x^2$ in the Pell bisection denominator (`main.tex:624`, `arXiv:2406.02937v1`)**:
   - **Compiled display**: For $a = 2, b = 1, m = 2, j = 0$, Proposition 8 (Equation (15), `main.tex:589-590`) gives denominator $1 - L_{2,1}(2) x + (-1)^2 x^2 = 1 - 6 x + x^2$ (matching parameters $a' = 6, b' = -1$ used on `main.tex:628, 631`), whereas `main.tex:624` prints $1 - 6 x - x^2$.
   - **Counterexample**: $[X^3]\left((1 - 6 X - X^2) \sum_{n=0}^\infty F_{2,1}(2 n) X^n\right) = -4 \ne 0 = [X^3](2 X)$ (`Papers.arxiv_2406_02937.not_pell_bisection_genFibSeries_sub_X_sq`).
   - **Sharp repair**: $(1 - 6 X + X^2) \sum_{n=0}^\infty F_{2,1}(2 n) X^n = 2 X$ (`Papers.arxiv_2406_02937.pell_bisection_genFibSeries_eq`).

8. **Closed-form simplification in Example 4 (`main.tex:699`, `arXiv:2406.02937v1`)**:
   - **Compiled display**: For $a = 1, b = -2, m = 3, j = 1$, the multisection formula gives $\sum_{n=0}^\infty C(n) L_{1,-2}(3 n + 1) x^n = V_1(x, -5, -8) + 6 V_3(x, -5, -8)$ (`Papers.arxiv_2406_02937.example4_catMultisectionGenLucasSeries_eq` and `Papers.arxiv_2406_02937.hasSum_example4_catMultisectionGenLucas_repaired`), whereas `main.tex:699` collapses $V_1(x, -5, -8) + 6 V_3(x, -5, -8)$ to $\frac{\sqrt{\sqrt{128 x^2 + 16 x + 1} - 8 x - 1}}{\sqrt{8}\, x}$ (having $16 x$ instead of $20 x = -4(-5)x$ inside the inner square root and omitting the constant term from $V_3$).
   - **Counterexample**: At $x = 1 / 64$, the convergent series equals $V_1(1/64, -5, -8) + 6 V_3(1/64, -5, -8) < 1.3$, whereas the literal expression at `main.tex:699` exceeds $1.6$ (`Papers.arxiv_2406_02937.not_hasSum_example4_catMultisectionGenLucas_literal`).
   - **Sharp repair**: `Papers.arxiv_2406_02937.hasSum_example4_catMultisectionGenLucas_repaired` proves the exact series identity $\sum_{n=0}^\infty C(n) L_{1,-2}(3 n + 1) x^n = V_1(x, -5, -8) + 6 V_3(x, -5, -8)$ for $0 < x < 1 / (8 \sqrt{2})$.

9. **Missing factor $b = 2$ in the Jacobsthal weighted-sum display (`main.tex:361`, `arXiv:2406.02937v1`)**:
   - **Compiled display**: Specializing Equation (9) (`main.tex:349`) to Jacobsthal numbers ($a = 1, b = 2, m = 0, k = 1$), `main.tex:361` writes $\sum_{i=0}^n F_{1,2}(i)^2 L_{1,2}(n - i) F_{1,2}(n - i) = F_{1,2}(n) \frac{(n - 1) F_{1,2}(n + 1) + (n + 1) F_{1,2}(n - 1)}{9}$, omitting the factor $b = 2$ on the second numerator term.
   - **Counterexample**: At $n = 2$, $\sum_{i=0}^2 F_{1,2}(i)^2 L_{1,2}(2 - i) F_{1,2}(2 - i) = 1$, whereas the printed right-hand side evaluates to $F_{1,2}(2) \frac{(2 - 1) F_{1,2}(3) + (2 + 1) F_{1,2}(1)}{9} = \frac{3 + 3}{9} = \frac{2}{3} \ne 1$.
   - **Sharp repair**: Restoring the factor $b = 2$ yields $9 \sum_{i=0}^n J_i^2 j_{n - i} J_{n - i} = J_n ((n - 1) J_{n + 1} + 2 (n + 1) J_{n - 1})$ and its division form for all $n \ge 1$ (`Papers.arxiv_2406_02937.nine_mul_sum_jacobsthal_sq_mul_jacobsthalLucas_mul_jacobsthal` and `Papers.arxiv_2406_02937.sum_jacobsthal_sq_mul_jacobsthalLucas_mul_jacobsthal_eq_div`).

10. **Minor notation, subscript, and prose typographical slips in `main.tex` (`arXiv:2406.02937v1`)**:
    - `main.tex:224` (Proposition 3 prose): refers to $L(m)$ as "generalized Fibonacci numbers" rather than generalized Lucas numbers (`genLucas a b m` in `genFib_mul_add_two_add`).
    - `main.tex:365, 369, 373, 377` (Section 2 symmetric triangle identities): write $\sum_{k=0}^n T(n, k) F(k i + m) L(k(n - i) + m)$, reusing $k$ as both summation variable and step multiplier while leaving $i$ unbound; formalized with summation index `i` and step multiplier `k` (`genFib_mul_sum_of_symm'`, `two_pow_mul_genFib_eq_sum_choose`, `centralBinom_mul_genFib_eq_sum_choose_sq`, `factorial_succ_mul_genFib_eq_sum_eulerianNumber`).
    - `main.tex:401` (Section 3 reciprocal convolution): prints $p(n) F_1(n) = \sum_{i=}^{n-1} \frac{L(i)}{(i)} \frac{F(n - i)}{(n - i)}$ (omitting lower summation bound `1` and writing $F_1(n)$ for general $F(n)$); formalized for general $F_{a,b}(n)$ in `two_div_mul_harmonic_mul_genFib`.
    - `main.tex:597, 605, 620, 650, 654` (Subsection 4.1 intermediate steps): minor print typos `-(b)^m` for `-(-b)^m` (`main.tex:597`), unmatched parentheses `(F(m)` / `F(m(n+1)` (`main.tex:605, 650, 654`), and `Catalan numbers H(n)` for $C(n)$ (`main.tex:620`).
    - `main.tex:633, 635` (Subsection 4.1 Jacobsthal trisection): prints Pell subscripts $L_{2,1}(3) = 7$ and $F_{2,1}(3 n)$ for the Jacobsthal trisection ($a = 1, b = 2, m = 3, j = 0$), whereas `main.tex:639, 642` and the formalization (`jacobsthal_trisection_genFibSeries_eq`, `jacobsthal_trisection_catalan_eq`, `jacobsthal_trisection_harmonic_eq`) use $F_{1,2}(3 n)$ and $L_{1,2}(3) = 7$.
    - `main.tex:685, 693, 698` (Subsection 4.1 Examples 1, 3, and 4 prose introductions): misstate index or parameter labels relative to the adjacent displayed equations (`main.tex:685` writes $F_{1,2}(4 n + 1)$ for $F_{1,2}(4 n + 3)$ at `main.tex:687`; `main.tex:693` writes $m = 4, j = 1, a = 1, b = -1$ for $m = 2, j = 0, a = 1, b = 2$ at `main.tex:695`; `main.tex:698` writes $L_{1,-2}(2 n)$ for $L_{1,-2}(3 n + 1)$ at `main.tex:699`).

## Source & Attribution

- **Title**: *Identities and Generating Functions of Products of Generalized Fibonacci numbers, Catalan and Harmonic Numbers*
- **Author(s)**: Vladimir V. Kruchinin, Maria Y. Perminova
- **Copyright**: Copyright © 2024 Vladimir V. Kruchinin, Maria Y. Perminova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.02937 (`arXiv:2406.02937v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
