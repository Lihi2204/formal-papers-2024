# Construction of Permutation Polynomials over Finite Fields with the help of SCR polynomials

Lean 4 formalization of *Construction of Permutation Polynomials over Finite Fields with the help of SCR polynomials* by Bidushi Sharma and Dhiren Kumar Basnet (`arXiv:2404.00927v1`).

## Formalization Notes

The notes below record six statement discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2404.00927v1`), together with compiling Lean 4 counterexamples on finite fields in `Papers/arxiv-2404.00927/Counterexamples.lean` and the sharp amended statements formalized in the main modules.

---

### 1. Discriminant Sign Flip in Quadratic SCR Root & Permutation Criteria (Lemma 3.6, Theorem 3.7, Corollary 1(2))

- **Source location (`arXiv:2404.00927v1`)**: `main.tex`, Lemma 3.6 (lines 245–273), Theorem 3.7 (lines 274–278), and Corollary 1(2) (line 461).
- **Note**: In odd characteristic, Lemma 3.6 states that $C(x) = a^q + bx + ax^2$ ($a \in \mathbb{F}_{q^2} \setminus \mathbb{F}_q$, $b \in \mathbb{F}_q^*$, $(a^q + b + a)(a^q - b + a) \ne 0$) has no root in $\mu_{q+1}$ if and only if $b^2 - 4a^{q+1}$ is a **nonzero non-square** in $\mathbb{F}_q$. In the proof (line 265), the discriminant of the Möbius-transformed numerator $Ax^2 + Bx + C \in \mathbb{F}_q[x]$ is correctly computed as
  $$B^2 - 4AC = (b^2 - 4a^{q+1})(\delta^q - \delta)^2 \in \mathbb{F}_q.$$
  However, for any $\delta \in \mathbb{F}_{q^2} \setminus \mathbb{F}_q$ in odd characteristic, $\Delta = (\delta^q - \delta)^2 \in \mathbb{F}_q^*$ satisfies $\Delta^{(q-1)/2} = (\delta^q - \delta)^{q-1} = -1$, so $(\delta^q - \delta)^2$ is always a **non-square** in $\mathbb{F}_q^*$. Multiplying by $(\delta^q - \delta)^2$ therefore reverses quadratic residuacity in $\mathbb{F}_q^*$: $B^2 - 4AC$ is a non-square in $\mathbb{F}_q$ if and only if $b^2 - 4a^{q+1}$ is a **nonzero square** in $\mathbb{F}_q$. The same reversed condition is inherited by Theorem 3.7 and Corollary 1(2).
- **Counterexample (`Papers/arxiv-2404.00927/Counterexamples.lean`)**: `counterexample_lemma_3_8_and_thm_3_9` constructs $F = \mathbb{F}_{11}$, $E = \mathbb{F}_{11}[X]/(X^2 - 4X + 7)$, $a = \bar{X} \notin F$, and $b = 1 \in F^*$. Here $\gcd(3, 11 - 1) = 1$, $(a^{11} + 1 + a)(a^{11} - 1 + a) \ne 0$, and $b^2 - 4a^{12} = 6$ is a nonzero non-square in $\mathbb{F}_{11}$, yet $C(x)$ has the root $2a - 4 \in \mu_{12}$ and $ax^{23} + bx^{13} + a^{11}x^3$ fails to permute $E$.
- **Amended declarations (`Papers/arxiv-2404.00927/LowDegreeSCR.lean`, `SimpleForms.lean`)**: `no_root_mu_quad_odd_iff`, `permutes_mul_quad_odd_iff`, and `cor_4_1_2` replace the non-square condition on $b^2 - 4a^{q+1}$ with `b ^ 2 - 4 * Algebra.norm F a ≠ 0 ∧ IsSquare (b ^ 2 - 4 * Algebra.norm F a)`.

---

### 2. Discriminant Sign Flip in Frobenius-Quadratic and Reciprocal-Quadratic Criteria (Theorems 3.8, 3.12, 3.13(1) and Corollaries 1(4), 1(5), 3(3))

- **Source location (`arXiv:2404.00927v1`)**: `main.tex`, Theorem 3.8 (lines 279–291), Theorem 3.12 (lines 370–396), Theorem 3.13(1) (line 399), Corollary 1(4)–(5) (lines 464–466), and Corollary 3(3) (line 496).
- **Note**: Each of these odd-characteristic results reduces to Lemma 3.6 and consequently states that $b^2 - 4a^{q+1}$, $a^2 - b^2$, or $(a + a^q)^2 - (2b)^2$ is a **nonzero non-square** in $\mathbb{F}_q$, whereas the exact equivalence requires it to be a **nonzero square** in $\mathbb{F}_q$.
- **Counterexample (`Papers/arxiv-2404.00927/Counterexamples.lean`)**: `counterexample_thm_3_10_and_cor_4_1_4` constructs $F = \mathbb{F}_5$, $E = \mathbb{F}_5[X]/(X^2 + 2)$ (where $\gcd(3, 5 - 1) = 1$), and exhibits elements for which $b^2 - 4a^6 = 2$ (respectively $a^2 - b^2 = 3$) is a nonzero non-square in $\mathbb{F}_5$ while the corresponding trinomials fail to permute $E$.
- **Amended declarations (`Papers/arxiv-2404.00927/LowDegreeSCR.lean`, `HigherDegreeSCR.lean`, `SimpleForms.lean`)**: `permutes_mul_frob_quad_odd_iff`, `permutes_mul_recip_quad_base_odd_iff`, `permutes_mul_recip_quad_ext_odd_iff`, `cor_4_1_4`, `cor_4_1_5`, and `cor_4_3_3` state the nonzero-square condition in $F$.

---

### 3. Omitted $\gcd(s, q - 1) = 1$ Coprimality Hypotheses and Minor Typographical Formula Slips in Section 4 (Corollaries 1 and 3)

- **Source location (`arXiv:2404.00927v1`)**: `main.tex`, Corollary 1(2), 1(3), 1(4), 1(5), 1(6) (lines 461–468) and Corollary 3(2), 3(3) (lines 495–496).
- **Note**:
  1. By Lemma 2.1 and Theorem 3.2, a polynomial of the form $x^s B(x^{q-1}) C(x^{q-1})$ permutes $\mathbb{F}_{q^2}$ only if $\gcd(s, q - 1) = 1$. In Corollary 1(1) ($s = 3$, $q = 2^k$), the condition $\gcd(3, 2^k - 1) = 1$ is recorded as "$k$ is odd". However, the same exponent $s = 3$ in odd characteristic (Corollaries 1(2), 1(4), 1(5), and 3(3)) requires $\gcd(3, q - 1) = 1$, and the exponent $s = q + 2$ in even characteristic $q = 2^k$ (Corollaries 1(6) and 3(2)) requires $\gcd(2^k + 2, 2^k - 1) = \gcd(3, 2^k - 1) = 1$, i.e., $k$ odd. When $\gcd(3, q - 1) = 3$, $x \mapsto x^s$ is 3-to-1 on $\mathbb{F}_q^*$ and the polynomial maps $0$ and the cube roots of unity to $0$.
  2. Minor typographical slips in the displayed statements of Corollaries 1 and 3 are also corrected to match their proofs: in Corollary 1(3), the trace condition has numerator factor $(a^q + b)^3$ rather than $(a^q + a)^3$ and denominator exponent $(a^{q+1} + b^2)^2$ rather than $(a^{q+1} + b^2)^q$ (cf. Theorem 3.11, line 318); in Corollary 1(5), the non-vanishing hypothesis at $x = \pm 1$ is $(a + a^q + 2b)(a + a^q - 2b) \ne 0$ rather than $(a + a^q + b)(a + a^q - b) \ne 0$ (cf. Theorem 3.13(1), line 399); in Corollary 1(6), $b \in \mathbb{F}_q^*$ (nonzero, as in Theorem 3.13(2), line 400), and the middle term exponent is $(q - 1)(m + q) + q + 2$ rather than $(q - 1)(m + 2) + q + 2$; and in Corollary 3(3), the non-vanishing hypothesis is $(a + a^q + 2b)(a + a^q - 2b) \ne 0$ rather than $(a + a^q + 2b)(a + a^q - b) \ne 0$.
- **Counterexamples (`Papers/arxiv-2404.00927/Counterexamples.lean`)**:
  - `counterexample_omitted_coprime_odd` constructs $F = \mathbb{F}_7$ ($\gcd(3, 7 - 1) = 3 \ne 1$) and $E = \mathbb{F}_7[X]/(X^2 + 1)$, exhibiting valid coefficients for Corollaries 1(2), 1(4), 1(5), and 3(3) whose trinomials fail to permute $E$.
  - `counterexample_omitted_odd_finrank_even` constructs $F = \mathbb{F}_4 = \mathbb{F}_2[X]/(X^2 + X + 1)$ ($k = 2$ even) and $E = \mathbb{F}_{16}$, exhibiting valid coefficients for Corollaries 1(6) and 3(2) whose trinomials fail to permute $E$.
- **Amended declarations (`Papers/arxiv-2404.00927/SimpleForms.lean`)**: `cor_4_1_2`, `cor_4_1_3`, `cor_4_1_4`, `cor_4_1_5`, `cor_4_1_6`, `cor_4_3_2`, and `cor_4_3_3`.

---

### 4. Omitted Degree and Non-Root Hypotheses in Theorem 3.15

- **Source location (`arXiv:2404.00927v1`)**: `main.tex`, Theorem 3.15 (lines 428–446).
- **Note**: Theorem 3.15 takes an arbitrary irreducible monic polynomial $f(x) = x^m + b_1 x^{m-1} + \cdots + b_m \in \mathbb{F}_q[x]$ and $\delta \in \mathbb{F}_{q^2} \setminus \mathbb{F}_q$, and forms the homogenized polynomial
  $$C(x) = (\delta x - \beta \delta^q)^m + b_1 (\delta x - \beta \delta^q)^{m-1}(x - \beta) + \cdots + b_m (x - \beta)^m.$$
  Two boundary hypotheses are omitted:
  1. When $m = \deg(f) = 1$, $f(x) = x + b_1$ is irreducible over $\mathbb{F}_q$, yet its unique root $\xi = -b_1$ lies in $\mathbb{F}_q$, so $\alpha = \beta(\delta^q + b_1)/(\delta + b_1) \in \mu_{q+1}$ is a root of $C(x)$ (contradicting line 445, which requires $\xi \notin \mathbb{F}_q$). Thus $m = \deg(f) \ge 2$ is required.
  2. The leading coefficient of $x^m$ in $C(x)$ is $\delta^m + b_1 \delta^{m-1} + \cdots + b_m = f(\delta)$. If $f(\delta) = 0$ (for example, $m = 2$ and $f$ is the minimal polynomial of $\delta$ over $\mathbb{F}_q$), then $\deg(C) < m$, so the exponent congruence $s \equiv r + \deg(C) \pmod{q+1}$ fails. Thus $f(\delta) \ne 0$ is required.
- **Counterexamples (`Papers/arxiv-2404.00927/Counterexamples.lean`)**:
  - `counterexample_thm_3_17_deg_one` takes $F = \mathbb{F}_5$, $E = \mathbb{F}_5[X]/(X^2 + 2)$, $f(X) = X - 1$ ($\deg f = 1$), $\beta = 1$, and $\delta = \bar{X}$, showing that $C(x)$ has the root $(\delta^5 - 1)/(\delta - 1) \in \mu_6$ and $x C(x^4)$ fails to permute $E$.
  - `counterexample_thm_3_17_root_delta` takes $F = \mathbb{F}_5$, $E = \mathbb{F}_5[X]/(X^2 + 2)$, $f(X) = X^2 + 2$, $\beta = 1$, and $\delta = \bar{X}$ (so $f(\delta) = 0$), showing that the quadratic term cancels and $\deg(C) \le 1 < 2$.
- **Amended declaration (`Papers/arxiv-2404.00927/MobiusSCR.lean`)**: `permutes_mul_mobius_irred_iff` includes `2 ≤ f.natDegree` and `f.eval₂ (algebraMap F E) δ ≠ 0`.

---

### 5. Unsatisfiable Non-Square Hypothesis in Even Characteristic in Corollary 2

- **Source location (`arXiv:2404.00927v1`)**: `main.tex`, Corollary 2 (lines 480–492).
- **Note**: Corollary 2 assumes that $\mathbb{F}_q$ has even characteristic and that "$-1$ is a non zero non square in $\mu_{q+1}$". In characteristic $2$, $-1 = 1 = 1^2$ with $1 \in \mu_{q+1}$, so $-1$ is always a square in $\mu_{q+1}$ (as shown in `cor_4_2_neg_one_is_square_mu`). Moreover, the auxiliary polynomial $B(x) = x^{q+1} + x^2$ satisfies $B(1) = 1 + 1 = 0$, and the pentanomial maps both $0 \mapsto 0$ and $1 \mapsto 0$, so it never permutes $\mathbb{F}_{q^2}$.
- **Counterexample (`Papers/arxiv-2404.00927/Counterexamples.lean`)**: `counterexample_cor_4_2` exhibits $F = \mathbb{F}_2$, $E = \mathbb{F}_2[X]/(X^2 + X + 1)$, and $a = \bar{X}$, $b = 1$, where $b^2 - 4a^3 = 1$ and $-1 = 1^2$ is a square in $\mu_3$, while the pentanomial maps $0 \mapsto 0$ and $1 \mapsto 0$.
- **Amended declarations (`Papers/arxiv-2404.00927/SimpleForms.lean`)**: `cor_4_2_neg_one_is_square_mu` and `cor_4_2_not_bijective`.

---

### 6. Omitted Base-Field Hypothesis $b \in \mathbb{F}_q^*$, Coprimality, and Discriminant Sign in Corollary 4

- **Source location (`arXiv:2404.00927v1`)**: `main.tex`, Corollary 4 (lines 506–515).
- **Note**: Corollary 4 states the pentanomial criterion for $b \in \mu_{q+1}$ rather than $b \in \mathbb{F}_q^*$, omits $\gcd(3, q - 1) = 1$ and $\gcd(5, q + 1) = 1$, and inherits the discriminant sign flip from Theorem 3.7:
  1. The proof applies Theorem 3.7 to $C(x) = a^q + bx + ax^2$, which requires $b \in \mathbb{F}_q^*$ (for $b \in \mu_{q+1} \setminus \mathbb{F}_q^*$, $x^2 C^{(q)}(1/x) = a^q + b^q x + ax^2 \ne C(x)$, so $C$ is not an SCR polynomial and $b^2 - 4a^{q+1}$ need not even lie in $\mathbb{F}_q$).
  2. For $B(x) = x^q + x^{q-2}$, the ratio $x B(x)^q / B(x)$ evaluates on $\mu_{q+1}$ to $x^5$ rather than $x^3$, so $\gcd(5, q + 1) = 1$ (`Nat.Coprime 5 (qCard F + 1)`) is required for $x \mapsto x^5$ to permute $\mu_{q+1}$.
  3. The exponent shift is $s = 3$, requiring $\gcd(3, q - 1) = 1$.
  4. By Theorem 3.7, the exact condition is that $b^2 - 4a^{q+1}$ is a **nonzero square** in $\mathbb{F}_q$.
- **Counterexample (`Papers/arxiv-2404.00927/Counterexamples.lean`)**: `counterexample_cor_4_4` constructs $F = \mathbb{F}_{13}$, $E = \mathbb{F}_{13}[X]/(X^2 - 2)$ (where $-1$ is a non-square in $\mu_{14}$ and $\gcd(3, 12) = 3 \ne 1$, as well as a pair with $b \in \mu_{14} \setminus \mathbb{F}_{13}^*$ and non-square discriminant), showing that the literal statement fails in both respects.
- **Amended declaration (`Papers/arxiv-2404.00927/SimpleForms.lean`)**: `cor_4_4` requires `(hb : b ≠ 0)` for `b : F` (`b ∈ F*`), `Nat.Coprime 5 (qCard F + 1)`, `Nat.Coprime 3 (qCard F - 1)`, and `b ^ 2 - 4 * Algebra.norm F a ≠ 0 ∧ IsSquare (b ^ 2 - 4 * Algebra.norm F a)`.

---

### 7. Variable-Name Typo in Theorem 3.14

- **Source location (`arXiv:2404.00927v1`)**: `main.tex`, Theorem 3.14 (lines 410–412).
- **Note**: The statement of Theorem 3.14 writes $s \in \mathbb{F}_{q^2} \setminus \mathbb{F}_q$ in place of $\delta \in \mathbb{F}_{q^2} \setminus \mathbb{F}_q$ (matching the $\delta$ appearing in the displayed polynomial and in the proof).
- **Formalized declaration (`Papers/arxiv-2404.00927/MobiusSCR.lean`)**: `not_permutes_mul_mobius_diff` uses `{β δ : E}` with `(hδ : δ ∉ Set.range (algebraMap F E))`.

## Source & Attribution

- **Title**: *Construction of Permutation Polynomials over Finite Fields with the help of SCR polynomials*
- **Author(s)**: Bidushi Sharma, Dhiren Kumar Basnet
- **Copyright**: Copyright © 2024 Bidushi Sharma, Dhiren Kumar Basnet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00927 (`arXiv:2404.00927v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All declarations reside inside `namespace Papers.arxiv_2404_00927` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Over a quadratic extension $E / F$ of finite fields (`[Field F] [Fintype F] [Field E] [Algebra F E]` with `Module.finrank F E = 2` and $q = \lvert F \rvert$), the formalization covers every formalizable definition, lemma, theorem, and corollary in Sections 2, 3, and 4 of `main.tex` (`arXiv:2404.00927v1`):

- **Section 2 (Preliminaries)**: relative $q$-Frobenius endomorphism `frobq`, $(q+1)$-th roots of unity `mu`, multiplicative-composition permutation reduction (`permutes_mul_pow_comp_iff`, Lemma 2.1), rational-function reduction on $\mu_{q+1}$ (`bijOn_mu_iff_no_root_and_recip`, Lemma 2.2), self-conjugate reciprocal (SCR) polynomials (`IsSCR`, Definition 2.1), quadratic SCR root criterion in even characteristic (`has_root_mu_quad_even_iff`, Lemma 2.3), fractional linear (Möbius) bijections $\mu_{q+1} \leftrightarrow F \cup \{\infty\}$ (`mobius_mapsTo_range_iff`, Lemma 2.4), Artin–Schreier trace solvability (`exists_sq_add_self_eq_iff`, Lemma 2.5), and Leonard–Williams depressed cubic root-free characterization in even characteristic (`no_root_depressed_cubic_even_iff`, Lemma 2.6).
- **Section 3 (Main Results)**: general SCR permutation criterion (`permutes_mul_scr_iff`, Theorem 3.2), degree-1 SCR root existence and non-permutation (`exists_root_mu_scr_deg_one`, `not_permutes_mul_scr_deg_one`, Lemma 3.3 & Theorem 3.4), quadratic and Frobenius-quadratic SCR permutation characterizations in even and odd characteristic (`permutes_mul_quad_even_iff`, `permutes_mul_quad_odd_iff`, `permutes_mul_frob_quad_odd_iff`, `permutes_mul_frob_quad_even_iff`, Theorems 3.5–3.9), degree-3 binomial criterion (`permutes_mul_binom_deg_three_iff`, Theorem 3.10), degree-3 symmetric SCR quadrinomials in even characteristic (`permutes_mul_cubic_even_iff`, Theorem 3.11), degree-$(q+1)$ reciprocal-quadratic reductions (`permutes_mul_recip_quad_base_odd_iff`, `permutes_mul_recip_quad_ext_odd_iff`, `permutes_mul_recip_quad_ext_even_iff`, Theorems 3.12–3.13), Möbius-power difference non-permutation (`not_permutes_mul_mobius_diff`, Theorem 3.14), and irreducible-pullback SCR permutation criterion (`permutes_mul_mobius_irred_iff`, Theorem 3.15).
- **Section 4 (Permutation Polynomials with Simple Forms)**: explicit families of permutation trinomials, quadrinomials, and pentanomials (`cor_4_1_1`–`cor_4_1_6`, `cor_4_2_not_bijective`, `cor_4_3_1`–`cor_4_3_3`, `cor_4_4`, Corollaries 1–4).

Six statement discrepancies in `arXiv:2404.00927v1` are corrected in the corresponding theorem signatures and verified via compiling finite-field counterexamples in `Papers/arxiv-2404.00927/Counterexamples.lean` (see `## Formalization Notes`).

## Section-to-Module Mapping

| Source section / statement | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2: Lemmas 2.1, 2.2 | `Papers/arxiv-2404.00927/Preliminaries.lean` | `qCard`, `mu`, `frobq`, `permutes_mul_pow_comp_iff`, `bijOn_mu_iff_no_root_and_recip` |
| Section 2: Def 2.1, Lemmas 2.3, 2.5 | `Papers/arxiv-2404.00927/SCRBasics.lean` | `IsSCR`, `exists_sq_add_self_eq_iff`, `has_root_mu_quad_even_iff` |
| Section 2: Lemmas 2.4, 2.6 | `Papers/arxiv-2404.00927/FieldEquations.lean` | `mobiusMuToBase`, `mobiusBaseToMu`, `mobius_mapsTo_range_iff`, `no_root_depressed_cubic_even_iff` |
| Section 3: Lemma 3.1–Theorem 3.10 | `Papers/arxiv-2404.00927/LowDegreeSCR.lean` | `IsAdmissibleB`, `bijOn_mu_mul_scr_iff`, `permutes_mul_scr_iff`, `not_permutes_mul_scr_deg_one`, `permutes_mul_quad_even_iff`, `no_root_mu_quad_odd_iff`, `permutes_mul_quad_odd_iff`, `permutes_mul_frob_quad_odd_iff`, `permutes_mul_frob_quad_even_iff`, `permutes_mul_binom_deg_three_iff` |
| Section 3: Theorems 3.14, 3.15 | `Papers/arxiv-2404.00927/MobiusSCR.lean` | `not_permutes_mul_mobius_diff`, `mobiusIrredSCR`, `permutes_mul_mobius_irred_iff` |
| Section 3: Theorems 3.11, 3.12, 3.13 | `Papers/arxiv-2404.00927/HigherDegreeSCR.lean` | `permutes_mul_cubic_even_iff`, `permutes_mul_recip_quad_base_odd_iff`, `permutes_mul_recip_quad_ext_odd_iff`, `permutes_mul_recip_quad_ext_even_iff` |
| Section 4: Corollaries 1–4 | `Papers/arxiv-2404.00927/SimpleForms.lean` | `cor_4_1_1`–`cor_4_1_6`, `cor_4_2_neg_one_is_square_mu`, `cor_4_2_not_bijective`, `cor_4_3_1`–`cor_4_3_3`, `cor_4_4` |
| Formalization notes counterexamples | `Papers/arxiv-2404.00927/Counterexamples.lean` | `counterexample_lemma_3_8_and_thm_3_9`, `counterexample_thm_3_10_and_cor_4_1_4`, `counterexample_omitted_coprime_odd`, `counterexample_omitted_odd_finrank_even`, `counterexample_thm_3_17_deg_one`, `counterexample_thm_3_17_root_delta`, `counterexample_cor_4_2`, `counterexample_cor_4_4` |
