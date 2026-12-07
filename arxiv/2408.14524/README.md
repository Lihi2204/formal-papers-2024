# Prime Divisors of the Index of a Quadrinomial (`arXiv:2408.14524v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer strictly to the compiled text of Tapas Chatterjee and Karishan Kumar, *"On characterization of prime divisors of the index of a quadrinomial"* (`arXiv:2408.14524v2`, `main.tex`).

### 1. Closed-Form Discriminant Formula (Eq. (1), lines 149–153; repeated in lines 287–294 and 472–478)

- **Note**: In the displayed discriminant formula Eq. (1) (the first numbered equation in Section 1, distinct from Eq. (2) defining $M(x)$, and repeated in lines 287–294 and 472–478), the binomial sum $+\sum_{i=0}^{\lfloor (n-3)/2 \rfloor} [\cdots]$ appears with a $+$ sign inside the outer $(-1)^{(n+2)(n-1)/2}[\cdots]$ bracket, and the even-$n$ correction term $-(1 + (-1)^n)\frac{(n^2 c - ab)[((n-2)ab + cn)^2 - 4abc(n-1)^2]^{(n-2)/2}}{2^{n-2}}$ appears outside that outer sign bracket. In Gajdzica's formula (*Rocky Mountain J. Math.* 52 (2022), Theorem 4.1), both the binomial sum and the $(1 + (-1)^n)$ correction carry a $-$ sign inside the outer $(-1)^{(n+2)(n-1)/2}[\cdots]$ bracket.
- **Counterexample**: At $(n, a, b, c) = (5, 1, 3, 6)$ (where $n = 5 > 4$, $abc = 18 \neq 0$, $5^2 = 1 \cdot 25$, $\gcd(1, 25) = 1$, and $X^5 + X^4 + 3 X + 6$ is irreducible over $\mathbb{Q}$), the unedited display evaluates to $-2288277$, whereas the true discriminant is $2523285$ (`discr_quadrinomial_unedited_counterexample` in `Papers/arxiv_2408_14524/DiscriminantFormula.lean`).
- **Amended formalization**: `discr_quadrinomial` in `Papers/arxiv_2408_14524/DiscriminantFormula.lean` establishes the exact sign-aligned identity for all $n > 4$ and $abc \neq 0$.

### 2. Lemma 2.5 (lines 268–282) and Theorem 1.2(3) (line 169)

- **Note**: Under $p \nmid a$, $p \mid b$, and $p \mid c$, the reduction modulo $p$ is $\bar{f}(X) = X^{n-1}(X + \bar{a})$. Because the factor $X + \bar{a}$ has multiplicity $1$ (not $\ge 2$), Dedekind's criterion tests only whether the multiplicity-$(n-1)$ factor $X$ divides $\bar{M}(X) = \overline{(b/p)} X + \overline{(c/p)}$, which occurs if and only if $p^2 \mid c$. Including the divisibility condition at $X + \bar{a}$ adds the extraneous requirement $p^2 \nmid (ab - c)$.
- **Counterexample**: For $(n, a, b, c, k, p) = (5, 25, 3, 84, 1, 3)$, $f(X) = X^5 + 25 X^4 + 3 X + 84$ is irreducible over $\mathbb{Q}$ and satisfies $5^2 = 25 \cdot 1$, $\gcd(25, 1) = 1$, $3 \nmid 25$, $3 \mid 3$, and $3 \mid 84$. Since $3^2 \nmid 84$, we have $3 \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]]$, even though $3^2 \mid (25 \cdot 3 - 84) = -9$ (`erratum_2_lemma_2_5_counterexample` in `Papers/arxiv_2408_14524/ExamplesAndErrata.lean`).
- **Amended formalization**: `dvd_index_quadrinomial_of_not_dvd_a_of_dvd_b_of_dvd_c_iff` (`Papers/arxiv_2408_14524/SpecialCases.lean`) and `prime_not_dvd_index_quadrinomial_case3` (`Papers/arxiv_2408_14524/Theorem12Cases1To5.lean`) prove the sharp equivalence $p \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]] \iff p^2 \nmid c$.

### 3. Proposition 1.4 (lines 217–225, 470–495)

- **Note**: In the proof of Proposition 1.4 (lines 482–485), the two terms arising from the $(1 + (-1)^n)$ term and the binomial sum in Eq. (1) appear with opposite signs due to the sign discrepancy in Eq. (1). When both terms carry the same sign inside the outer $(-1)^{(n+2)(n-1)/2}$ factor, they cancel identically modulo $p$ whenever $p \nmid a$, $p \nmid b$, $p \mid c$, and $p \mid (n - 1)$, so $p \nmid D(f)$ and hence $p \nmid D_K$ hold unconditionally.
- **Counterexample**: For $(n, a, b, c, k, p) = (10, 100, 5, 15, 1, 3)$, $f(X) = X^{10} + 100 X^9 + 5 X + 15$ is Eisenstein at $5$ and satisfies $10^2 = 100 \cdot 1$, $\gcd(100, 1) = 1$, $3 \nmid 100$, $3 \nmid 5$, $3 \mid 15$, and $3 \mid (10 - 1)$. We have $3 \nmid D_K$, whereas the preprint's binomial sum evaluates to $\sum_{i=0}^{3} \binom{7}{2i}\frac{8}{8-2i} = 127 \equiv 1 \pmod{3}$ (`erratum_3_prop_1_4_counterexample` in `Papers/arxiv_2408_14524/ExamplesAndErrata.lean`).
- **Amended formalization**: `not_dvd_field_discr_of_not_dvd_of_dvd_c_of_dvd_sub_one` (`Papers/arxiv_2408_14524/SpecialCases.lean`) establishes $p \nmid D(f)$ and $p \nmid D_K$ unconditionally under the hypotheses of Proposition 1.4.

### 4. Theorem 1.2(6)(I)(i)–(iii) (lines 185–195, 378–432)

- **Discrepancies**:
  1. **Case (6)(I)(i) (line 185 & line 401)**: First, $v_0$ is printed as $(c + a(-b)^{p^r})/p$ using $p^r$ instead of $p^{r_0}$ where $p^{r_0} \parallel (n - 1)$ (while $p \nmid n$). Second, when $p \nmid (ab - c)$, we have $(-\bar{a})^{n-1} + \bar{b} = \bar{b} - \bar{c}\bar{a}^{-1} \neq \bar{0}$ in $\mathbb{F}_p$, so in $\bar{f}(X) = (X + \bar{a})(X^{m_0} + \bar{b})^{p^{r_0}}$ the linear factor $X + \bar{a}$ has multiplicity $1$ (whereas if $p \mid (ab - c)$ then $X + \bar{a}$ divides $X^{m_0} + \bar{b}$ and has multiplicity $p^{r_0} + 1 \ge 2$). Thus when $p \nmid (ab - c)$, Dedekind's criterion tests only common roots of $\bar{v}_1 X + \bar{v}_0$ and $X^{n-1} + \bar{b}$, yielding the degree-$(n-1)$ condition $p \nmid v_1[(-v_0)^{n-1} + b v_1^{n-1}]$ rather than the degree-$n$ product containing the multiplicity-$1$ factor $(-v_0 + a v_1)$.
  2. **Cases (6)(I)(ii)–(iii) (lines 186–195 & lines 409–431)**: The quadratic discriminant $(\bar{a})^2 - \bar{c}\bar{a}(\bar{b})^{-1}$ (or its analogue in Case (6)(I)(iii)) need not be a quadratic residue in $\mathbb{F}_p$, and a root $\zeta \in \overline{\mathbb{F}}_p$ of the quadratic equation need not satisfy the derivative equation $\bar{a}\zeta^{n-2} = \bar{b}$ (respectively $\zeta^{n-2}(\bar{n}\zeta + \bar{a}(\overline{n-1})) + \bar{b} = \bar{0}$). Quantifying over roots $\zeta \in \overline{\mathbb{F}}_p$ satisfying both equations avoids square-root ambiguity over $\mathbb{F}_p$ and restricts to genuine repeated roots of $\bar{f}$.
- **Counterexamples**:
  1. For $(n, a, b, c, k, p) = (10, 4, 2, 26, 25, 3)$, $X^{10} + 4 X^9 + 2 X + 26$ is irreducible and satisfies $3 \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]]$, whereas $(26 + 4(-2)^{3^0})/3 = 6$ differs from $v_0 = -674$ and $3 \mid ((-v_0)^{10} + 4 v_1 (-v_0)^9 - 2 v_1^9 v_0 + 26 v_1^{10})$ (`erratum_4a_case6_sub1_counterexample`).
  2. For $(n, a, b, c, k, p) = (5, 1, 1, 17, 25, 5)$, $X^5 + X^4 + X + 17$ is irreducible and satisfies $5 \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]]$, while the non-repeated root $\zeta = -1 + 2 = 1 \in \mathbb{F}_5$ satisfies $1 \cdot 1^3 = 1 = b$ (`erratum_4b_case6_sub2_counterexample`).
  3. For $(n, a, b, c, k, p) = (7, 1, 2, 11, 49, 5)$, $X^7 + X^6 + 2 X + 11$ is irreducible and satisfies $5 \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]]$, while $X^2 + q_1 X + q_0 = X^2 + X + 3 = (X - 1)(X - 3)$ in $\mathbb{F}_5[X]$ fails the first disjunct at $\zeta = 1$ ($l_1 = 2$) and fails coprimality with $\bar{M}(X)$ at the non-repeated root $\zeta = 3$ where $\bar{M}(3) = 0$ (`erratum_4c_case6_sub3_counterexample`).
- **Amended formalization**: `thm12Case6OddSub1`, `thm12Case6OddSub2`, and `thm12Case6OddSub3` (`Papers/arxiv_2408_14524/Theorem12Conditions.lean`), proven equivalent to $p \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]]$ in `Papers/arxiv_2408_14524/Theorem12Case6.lean`.

### 5. Minor Typographical Note in Corollary 1.3 (line 210)

- **Note**: Line 210 refers to "conditions (1) to (8) of the Theorem (1.2)", whereas Theorem 1.2 enumerates six top-level conditions (1)–(6). `adjoin_eq_top_quadrinomial_iff` (`Papers/arxiv_2408_14524/MainTheorem.lean`) quantifies over the six conditions of `thm12Condition`.

## Source & Attribution

- **Title**: *On characterization of prime divisors of the index of a quadrinomial*
- **Author(s)**: Tapas Chatterjee, Karishan Kumar
- **Copyright**: Copyright © 2024 Tapas Chatterjee, Karishan Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.14524 (`arXiv:2408.14524v2`, submitted `2024-08-26`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization covers the mathematical results of Chatterjee and Kumar (`arXiv:2408.14524v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Kummer–Dedekind factorization & Dedekind's index criterion** (Theorem 1.1, lines 141–144; Theorem 2.2; Lemma 2.4): prime-ideal decomposition of $p\mathcal{O}_K$ when $p \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]]$, canonical monic lifts `zmodMonicLift` and Dedekind cofactor `dedekindCofactor` (Eq. (2)), Dedekind's criterion for arbitrary lifts and `dedekindCofactor`, its repeated-root formulation over $\overline{\mathbb{F}}_p$, and the Eisenstein-type index criterion $p \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]] \iff p^2 \nmid a_0$.
- **Closed-form quadrinomial discriminant** (Eq. (1), lines 149–153): Gajdzica's explicit formula for $\mathrm{discr}(X^n + a X^{n-1} + b X + c)$ when $n > 4$ and $abc \neq 0$, proven via resultant factorization over the algebraic closure of $\mathbb{Q}(X_0, X_1, X_2)$ with the sign/bracket alignment documented in `## Formalization Notes`.
- **Arithmetic & polynomial prerequisites** (Lemma 2.1, Lemma 2.3, Lemma 2.6, Proposition 1.5, and amended Proposition 1.4 and Lemma 2.5): prime-square divisibility under $n^2 = a k$ with $\gcd(a, k) = 1$, prime-power trinomial composition, and non-divisibility criteria for $\mathrm{discr}(f)$, $D_K$, and $[\mathcal{O}_K : \mathbb{Z}[\theta]]$.
- **Main characterization theorem & monogenicity corollary** (Theorem 1.2, Corollary 1.3): complete six-case characterization of prime divisors $p \mid \mathrm{discr}(f)$ not dividing $[\mathcal{O}_K : \mathbb{Z}[\theta]]$ (incorporating the sharp amended statements of Cases (3) and (6)(I)(i)–(iii) documented in `## Formalization Notes`), together with the necessary and sufficient criterion for $\mathcal{O}_K = \mathbb{Z}[\theta]$. Note that Theorem 1.2 (`prime_not_dvd_index_quadrinomial_iff`) and Corollary 1.3 (`adjoin_eq_top_quadrinomial_iff`) hold without needing the non-vanishing hypothesis $abc \neq 0$ beyond $n > 4$, $n^2 = a k$, and $\gcd(a, k) = 1$.
- **Worked examples & counterexamples** (Section 4, Examples 4.1–4.4): complete verification of all four numerical examples in Section 4 on concrete `AdjoinRoot` number fields (and `quadrinomial 30030 44100 143 7507` for Example 4.4), together with number-field counterexamples for each item in `## Formalization Notes`.

## Module Map

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2408_14524/KummerDedekind.lean` | Theorem 1.1 (lines 141–144); Eq. (2) (lines 155–158) | `kummer_dedekind_factorization`, `zmodMonicLift`, `dedekindCofactor`, `dvd_map_dedekindCofactor_iff` |
| `Papers/arxiv_2408_14524/DedekindCriterion.lean` | Theorem 2.2; Lemma 2.4 | `dedekind_criterion_iff`, `not_dvd_index_iff_dedekindCofactor`, `not_dvd_index_iff_forall_repeated_root`, `not_dvd_index_iff_not_prime_sq_dvd_coeff_zero`, `adjoinRootIntegralPrimitiveElement` |
| `Papers/arxiv_2408_14524/QuadrinomialBase.lean` | Lemma 2.1; Lemma 2.3; discriminant & irreducibility tools | `quadrinomial`, `bezout_quadrinomial`, `prime_sq_dvd_of_sq_eq_mul_of_coprime`, `exists_poly_trinomial_comp_X_pow_prime_pow`, `not_dvd_discr_quadrinomial_of_dvd_of_not_dvd` |
| `Papers/arxiv_2408_14524/DiscriminantFormula.lean` | Eq. (1) (lines 149–153) | `discr_quadrinomial`, `discr_quadrinomial_unedited_counterexample` |
| `Papers/arxiv_2408_14524/SpecialCases.lean` | Lemma 2.5; Lemma 2.6; Proposition 1.5; Proposition 1.4 | `dvd_index_quadrinomial_of_not_dvd_a_of_dvd_b_of_dvd_c_iff`, `not_dvd_discr_and_index_of_dvd_a_of_not_dvd_b`, `not_dvd_discr_and_index_prop_1_5`, `not_dvd_field_discr_of_not_dvd_of_dvd_c_of_dvd_sub_one` |
| `Papers/arxiv_2408_14524/Theorem12Conditions.lean` | Theorem 1.2 (lines 160–206) | `thm12Case1`–`thm12Case6`, `thm12Condition`, `separable_X_pow_add_C` |
| `Papers/arxiv_2408_14524/Theorem12Cases1To5.lean` | Theorem 1.2 Cases (1)–(5) (lines 163–180, 309–363) | `prime_not_dvd_index_quadrinomial_case1`–`prime_not_dvd_index_quadrinomial_case5` |
| `Papers/arxiv_2408_14524/Theorem12Case6.lean` | Theorem 1.2 Case (6) (lines 182–203, 364–459) | `prime_not_dvd_index_quadrinomial_case6_odd_sub1`–`prime_not_dvd_index_quadrinomial_case6_even_sub2` |
| `Papers/arxiv_2408_14524/MainTheorem.lean` | Theorem 1.2; Corollary 1.3 | `prime_not_dvd_index_quadrinomial_case6`, `prime_not_dvd_index_quadrinomial_iff`, `adjoin_eq_top_quadrinomial_iff` |
| `Papers/arxiv_2408_14524/ExamplesAndErrata.lean` | Section 4 Examples 4.1–4.4; Formalization Notes 2–4 witnesses | `example_4_1`–`example_4_4`, `erratum_2_lemma_2_5_counterexample`–`erratum_4c_case6_sub3_counterexample` |
| `Papers/arxiv_2408_14524.lean` | Umbrella export | Re-exports all ten modules above |
