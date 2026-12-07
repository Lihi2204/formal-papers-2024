# Some new classes of permutation polynomials and their compositional inverses

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sartaj Ul Hasan and Ramandeep Kaur, *Some new classes of permutation
polynomials and their compositional inverses* (`arXiv:2407.12688v1`, published in *Finite Fields
and Their Applications*, Vol. 108, Article No. 102685, 2025).

## Scope

- **Completeness**: Formalizes all definitions, lemmas, theorems, propositions, tables, and
  remarks from Sections 2–4 of `main.tex` (Section 5 is a
  prose conclusion with no theorem statements).
- **Discrepancies and repairs**: Several local statements in Sections 3 and 4 admit concrete
  counterexamples on the paper's finite-field carriers (an omitted root equation in
  Theorem 3.7(1), a common-scalar typo in Proposition 4.1, column shifts and two entry typos
  in Table 1, and edge-case/linear-equivalence conditions in Section 4.2). Every discrepancy
  is formally witnessed by a concrete finite-field counterexample and paired with a sharp
  amended theorem; see `## Formalization Notes`.

## Formalization Notes

Notes documented during the Lean 4 formalization of Sartaj Ul Hasan and Ramandeep Kaur,
*Some new classes of permutation polynomials and their compositional inverses*,
`arXiv:2407.12688v1` (`main.tex`). Every item below is a
compiled claim whose literal statement fails under all standing hypotheses of the paper;
each is paired with a concrete finite-field counterexample and a sharp amended theorem
proved under standard Lean axioms in `namespace Papers.arxiv_2407_12688`.

1. **Theorem 3.7(1) (`main.tex:511`) — omitted
   second excluded equation when $q \equiv 0 \pmod{3}$**:
   - **Literal statement**: For $q = 3^m$, $f_4(X)$ is a permutation polynomial if and only if
     $a \in \mu_{q^2+q+1}$ is not a solution to $X^{q+1} + X + 1 = 0$ and $\gcd(s, q - 1) = 1$.
   - **Counterexample**: In $\mathbb{F}_{3^3}$ ($q = 3, m = 1, s = 3 > 1$), a root $a \in \mu_{13}$
     of $X^3 - X^2 - X - 1$ satisfies $a^{q+1} + a + 1 \neq 0$ and $\gcd(3, 2) = 1$, yet
     $a^{q+1} + a^q + 1 = 0$ forces $\det(D_1) = 0$, so $f_4(X)$ is not a permutation
     polynomial (`Papers.arxiv_2407_12688.exists_counterexample_permPolyF4_mod_three_eq_zero`).
   - **Formalization**: Excluding both $a^{q+1} + a + 1 = 0$ and $a^{q+1} + a^q + 1 = 0$ yields an
     exact characterization (`Papers.arxiv_2407_12688.isPermutation_permPolyF4_iff_of_mod_three_eq_zero`).

2. **Proposition 4.1 (`main.tex:568`) and cubic
   inverse display (`main.tex:574`) — common scalar $a^{-q s_i}$ instead of coordinate-specific
   $a_i^{-q s_i}$**:
   - **Literal statement**: Defines $\lambda_i(X) = a^{-q s_i} (\eta_i (X, X^q, \dots, X^{q^{n-1}})^T)^{r_i}$
     using a single parameter $a$ across all coordinates $i = 1, \dots, n$.
   - **Counterexample**: Over $\mathbb{F}_{2^3}$ with $a \in \mu_7 \setminus \{1\}$ and
     $b = a^2$ (class $f_5$ with $s = 3 > 1$, coordinate exponents $(1, 1, 3)$, $r = (2, 2, 3)$,
     $t = (1, 1, 1)$), using the common scalar $a^{-q t_i}$ fails to invert $f_5$
     (`Papers.arxiv_2407_12688.exists_counterexample_prop41_common_scalar`).
   - **Formalization**: Using the $i$-th parameter $a_i^{-q t_i}$ (here $a_1 = a$, $a_2 = b_t$, $a_3 = 1$)
     gives the exact compositional inverse (`Papers.arxiv_2407_12688.isCompositionalInverse_localMethodInvPoly_galoisField`,
     `Papers.arxiv_2407_12688.isCompositionalInverse_cubicExplicitInvPoly`).

3. **Table 1 (`main.tex:585–613`) — cyclic column
   shift in columns $t = 2, \dots, 6$ and two exponent typos in column $t = 1$**:
   - **Literal statement**: Lists the adjugate entries $a_{ij}, d_{3j}$ for $f_1, \dots, f_6$
     under columns $t = 1, \dots, 6$; column $1$ lists $a_{31} = a^{q - 2^k} + a^{2^k - 1}$
     and $a_{32} = a^{(2^k + 1) q} + a^{-1}$.
   - **Counterexamples**:
     - Over $\mathbb{F}_{2^3}$ ($q = 2, k = 1, s = 3$), the true adjugate entries $a_{31}, a_{32}$
       of `cubicAdjD1` for $f_1$ disagree with the printed column-$1$ formulas
       (`Papers.arxiv_2407_12688.exists_counterexample_table1_col1`).
     - Columns $t = 2, 3, 4, 5, 6$ correspond to $f_5, f_6, f_2, f_3, f_4$ respectively rather
       than $f_2, f_3, f_4, f_5, f_6$; over $\mathbb{F}_{5^3}$ ($q = 5, s = 3$), for a
       simultaneous witness $a \in \mu_{31} \setminus \{1\}$ where $f_2, \dots, f_6$ are all
       permutation polynomials, the true adjugate entry $d_{31}$ (`cubicAdjD2LastRow`) of $f_t$
       disagrees with the printed column-$t$ entry for every $t \in \{2, 3, 4, 5, 6\}$
       (`Papers.arxiv_2407_12688.exists_counterexample_table1_column_shift`).
   - **Formalization**: Replacing $a_{31}$ by $a^{q - 2^k} + a^{2^k q - 1}$ and $a_{32}$ by
     $a^{-2^k} + a^{-1}$ in column $1$, and aligning columns $2, 3, 4, 5, 6$ with
     $f_5, f_6, f_2, f_3, f_4$, gives verified compositional inverses for all six classes
     (`Papers.arxiv_2407_12688.isCompositionalInverse_permPolyF1` through
     `isCompositionalInverse_permPolyF6`).

4. **Section 4.2.1 (`main.tex:628`) — linear inequivalence of
   Table 2 permutation polynomials**:
   - **Literal statement**: Asserts that $f_1, \dots, f_6$ in Table 2 are linearly inequivalent
     among themselves because $L_i'(X) = L_j'(X)$ while $L_i(X) \neq L_j(X)$.
   - **Counterexamples**: Any two Table-2 permutation polynomials over $\mathbb{F}_{q^3}$ with
     the same exponent $s$ are in fact linearly equivalent via $\mathbb{F}_q$-linear
     automorphisms $A_1, A_2$ preserving $\ker(\mathrm{Tr}_m^{3m})$ and fixing $\mathbb{F}_q$
     (`Papers.arxiv_2407_12688.isLinearlyEquivalent_cubicTrace`), with concrete instances
     over $\mathbb{F}_{5^3}$ ($q = 5, s = 3 > 1$) and $\mathbb{F}_{2^3}$ ($q = 2, s = 3 > 1$)
     (`Papers.arxiv_2407_12688.exists_counterexample_table2_linearlyEquivalent`,
     `Papers.arxiv_2407_12688.exists_counterexample_table2_linearlyEquivalent_charTwo`).

5. **Proposition 4.4 (`main.tex:631–636`) —
   QM-inequivalence among Table 2 permutation polynomials**:
   - **Literal statement**: Asserts unconditionally that the permutation polynomials in Table 2
     are QM-inequivalent among themselves (and the proof relies on linear inequivalence).
   - **Counterexamples**:
     - At $k = 1$ over $\mathbb{F}_{2^3}$ ($q = 2, s = 3 > 1$), $f_1 = f_5$ identically
       (`Papers.arxiv_2407_12688.exists_counterexample_prop44_f1_eq_f5`).
     - At $a \in \mu_3 \setminus \{1\}$ (e.g. $a = 2 \in \mathbb{F}_{7^3}$, $q = 7, s = 5 > 1$),
       $f_5 = f_6$ identically (`Papers.arxiv_2407_12688.exists_counterexample_prop44_cube_eq_one`).
     - At $a \in \mu_7 \setminus \{1\} \subseteq \mu_{91}$ over $\mathbb{F}_{9^3} = \mathbb{F}_{3^6}$
       ($p = 3, m = 2, s = 5 > 1$, $(q - 1) \nmid (s - 1)$), $f_2 = f_5$ and $f_4 = f_6$
       identically (`Papers.arxiv_2407_12688.exists_counterexample_prop44_seven_torsion`).
     - When $(q - 1) \mid (s - 1)$ (e.g. $q = 2, s = 3$ or $q = 3, s = 3$), distinct classes
       with $b_1 \neq b_2$ can still be QM-equivalent (`Papers.arxiv_2407_12688.exists_counterexample_prop44_dvd`).
   - **Formalization**: When $(q - 1) \nmid (s - 1)$ and the middle parameters $b_1 \neq b_2$ are
     distinct, two Table-2 permutation polynomials sharing $a \in \mu_{q^2+q+1} \setminus \{1\}$
     and $s$ are QM-inequivalent (`Papers.arxiv_2407_12688.not_isQMEquivalent_cubicTrace`).

6. **Proposition 4.5 (`main.tex:664–667`) —
   linear inequivalence against permutation binomials $X^s + a X^{p^i}$**:
   - **Literal statement**: Asserts linear inequivalence for all positive integers $i, s$ with
     $\gcd(s, q - 1) = 1$.
   - **Counterexample**: When $x \mapsto x^s$ is additive on $\mathbb{F}_q$ (e.g. $p = 3, m = 1,
     s = 3, i = 2$), both $f_5(X)$ and the permutation binomial $X^3 + X^9$ are $3$-linearized
     permutation polynomials over $\mathbb{F}_{3^3}$, hence linearly equivalent
     (`Papers.arxiv_2407_12688.exists_counterexample_prop45`).
   - **Formalization**: Whenever $x \mapsto x^s$ is not additive on $\mathbb{F}_q$, every Table-2
     polynomial is linearly inequivalent to every binomial $b X^s + c X^{p^i}$ with $b \neq 0$
     (`Papers.arxiv_2407_12688.not_isLinearlyEquivalent_cubicTrace_binomial`,
     `not_isLinearlyEquivalent_permPolyF1_binomial`–`not_isLinearlyEquivalent_permPolyF6_binomial`).

7. **Proposition 4.6 (`main.tex:736–745`) —
   Table 3 Rows 1–5 (`[LHT]`)**:
   - **Literal statement**: Asserts linear and QM-inequivalence against Rows 1–5 without
     excluding additive exponents $s$ on $\mathbb{F}_q$.
   - **Counterexample**: Over $\mathbb{F}_{3^6}$ ($p = 3, m = 2, s = 3 > 1$) with $k = 3,
     s_1 = (3^6 + 1)/2 = 365$ (Row 1) and $k = 6, s_2 = (3^6 - 1)/2 + 3^6 = 1093$ (Row 2),
     both $f_5$ and the Row 1–2 polynomials collapse to $3$-linearized permutation polynomials,
     hence are linearly equivalent (`Papers.arxiv_2407_12688.exists_counterexample_prop46_additive`).
   - **Formalization**: Formalized the paper's exponent-generality argument (`prop46_exponent_generality`),
     sharp linear inequivalence for all odd $p$, all $k$, and all non-additive $s$ on $\mathbb{F}_q$
     (`Papers.arxiv_2407_12688.not_isLinearlyEquivalent_cubicTrace_table3Rows1To5`), and full
     all-$k$ QM-inequivalence across all five rows (`not_isQMEquivalent_cubicTrace_table3Row1`
     through `not_isQMEquivalent_cubicTrace_table3Row5` in `KnownClassProp46QM.lean`).

8. **Proposition 4.7 (`main.tex:747–752`) —
   Table 3 Row 6 (`[TW]`, $\phi(X) + \mathrm{Tr}(X)^s$ with $\phi \in \mathbb{F}_q[X]$)**:
   - **Literal statement**: Asserts both linear and QM-inequivalence because $L_t(X) \neq \phi(X)$.
   - **Counterexamples**:
     - At $a = 2 \in \mu_{57} \cap \mathbb{F}_7$ ($q = 7, s = 5$), $L_5(X) \in \mathbb{F}_7[X]$,
       so $f_5$ is both linearly and QM-equivalent to Row 6
       (`Papers.arxiv_2407_12688.exists_counterexample_prop47_cube_eq_one`).
     - Even when $a \notin \mathbb{F}_q$ and $s$ is non-additive on $\mathbb{F}_q$ (over
       $\mathbb{F}_{5^3}$ with $s = 3$), $f_5$ is linearly equivalent to Row 6 with
       $\phi(X) = X^5 - X \in \mathbb{F}_5[X]$
       (`Papers.arxiv_2407_12688.exists_counterexample_prop47_linearlyEquivalent_ne_baseField`).
     - When $(q - 1) \mid (s - 1)$ (over $\mathbb{F}_{3^3}$ with $s = s' = 3 > 1$,
       $a \in \mu_{13} \setminus \mathbb{F}_3$), $f_5$ is QM-equivalent (via $d = 1$) to Row 6
       with $\phi(X) = 2 X^9 \in \mathbb{F}_3[X]$
       (`Papers.arxiv_2407_12688.exists_counterexample_prop47_dvd`).
   - **Formalization**: Under $a \notin \mathbb{F}_q$ ($a^q \neq a$) and $(q - 1) \nmid (s - 1), (s' - 1)$,
     every Table-2 permutation polynomial is QM-inequivalent to Row 6
     (`Papers.arxiv_2407_12688.not_isQMEquivalent_cubicTrace_table3Row6`).

9. **Proposition 4.8 (`main.tex:754–759`) —
   Table 3 Rows 7–10 (`[VS]`, even characteristic)**:
   - **Literal statement**: Asserts linear and QM-inequivalence over fields of even
     characteristic without excluding additive $s$ when $m \equiv 1, 2 \pmod{3}$.
   - **Counterexample**: At $m = 1, s = 2 > 1$ over $\mathbb{F}_{2^3}$, both $f_5$ and Row 8
     (`table3Row8Poly 1 2 γ` for $\gamma \in \mathbb{F}_{2^3} \setminus \{0, 1\}$) collapse to
     $2$-linearized permutation polynomials, hence are linearly equivalent
     (`Papers.arxiv_2407_12688.exists_counterexample_prop48_linearlyEquivalent`).
   - **Formalization**: Formalized the paper's degree-generality argument for $3 \mid m$
     (`Papers.arxiv_2407_12688.prop48_degree_generality`), sharp linear inequivalence against
     all four Rows 7–10 (`Papers.arxiv_2407_12688.not_isLinearlyEquivalent_evenChar_table3Rows7To10`),
     and sharp QM-inequivalence against all four Rows 7–10 for all $m > 0$,
     $\gamma \notin \{0, 1\}$, non-additive $s$ on $\mathbb{F}_{2^m}$, and
     $(2^m - 1) \nmid (s' - 1)$
     (`Papers.arxiv_2407_12688.not_isQMEquivalent_evenChar_table3Rows7To10`).

10. **Proposition 4.9 (`main.tex:761–766`) —
    Table 3 Row 11 (`[WY1]`)**:
    - **Literal statement**: Asserts unconditionally that Table-2 permutation polynomials are
      QM-inequivalent to Row 11 (the proof only checks $d = 1$ and omits $d = q, q^2$).
    - **Counterexamples**:
      - Over $\mathbb{F}_{7^3}$ ($q = 7, s = 5, a = 2 \in \mu_{57}$), $f_5$ is QM-equivalent
        to Row 11 with $(a_0, c_0, \gamma) = (6, 2, 1)$ via $d = q^2 = 49$
        (`Papers.arxiv_2407_12688.exists_counterexample_prop49_row11`).
      - When $(q - 1) \mid (s - 1)$ (over $\mathbb{F}_{3^3}$ with $q = 3, s = s' = 3 > 1$),
        there exists $a \in \mu_{13} \setminus \{1\}$ with pairwise distinct `linPartF5`
        coefficients where $f_5$ is QM-equivalent to `table3Row11Poly 3 1 3 1 2 1` via $d = 9$
        (`Papers.arxiv_2407_12688.exists_counterexample_prop49_dvd`).
    - **Formalization**: When $(q - 1) \nmid (s - 1)$, $(q - 1) \nmid (s' - 1)$, and the three
      linear-part coefficients $2$, $a + b$, $a^{1+q^2} + b^{1+q^2}$ are pairwise distinct,
      $f_t$ is QM-inequivalent to Row 11
      (`Papers.arxiv_2407_12688.not_isQMEquivalent_cubicTrace_table3Row11`).

11. **Proposition 4.11 (`main.tex:775–782`) —
    Table 3 Rows 16–18 (`[YD2]` Cor. 6.2–6.3, `[ZZH]` Prop. 2)**:
    - **Literal statement**: Asserts linear and QM-inequivalence against Rows 16–18 without
      excluding additive exponents $s$ on $\mathbb{F}_q$ (or $(q - 1) \mid (s - 1)$ for Row 18).
    - **Counterexamples**:
      - Over $\mathbb{F}_{3^3}$ with $s = s' = 3 > 1$, $f_5$ is a $3$-linearized permutation
        polynomial linearly equivalent to collapsed Row 16 (`table3Row16Poly X 0 3`) and
        collapsed Row 17 (`table3Row17Poly E 3 3 3`)
        (`Papers.arxiv_2407_12688.exists_counterexample_prop411_row16_additive`).
      - Over $\mathbb{F}_{2^6}$ ($m = 2, q = 4, k = 3, s = 4 > 1, s' = 36 > 1$, with $m \nmid k$
        and $(q - 1) \mid (s - 1)$), `permPolyF5 2 2 4 a` (for $a \in \mu_3 \setminus \{1\}$)
        is QM-equivalent (via $d = 2$) to Row 18 (`table3Row18Poly E 3 36`)
        (`Papers.arxiv_2407_12688.exists_counterexample_prop411_qm_additive`).
    - **Formalization**: For all non-additive $s$ on $\mathbb{F}_q$ (and unconditionally for linear
      inequivalence against non-collapsed Rows 17–18), sharp linear and full all-$k$
      QM-inequivalence hold (`Papers.arxiv_2407_12688.not_isLinearlyEquivalent_cubicTrace_table3Row16`,
      `not_isQMEquivalent_cubicTrace_table3Row16`,
      `not_isLinearlyEquivalent_cubicTrace_table3Row17`,
      `not_isLinearlyEquivalent_cubicTrace_table3Row18`, and full all-$k$
      `not_isQMEquivalent_cubicTrace_table3Row17`, `not_isQMEquivalent_cubicTrace_table3Row18`
      in `KnownClassProp411QM.lean`).

## Source & Attribution

- **Title**: *Some new classes of permutation polynomials and their compositional inverses*
- **Author(s)**: Sartaj Ul Hasan, Ramandeep Kaur
- **Copyright**: Copyright © 2024 Sartaj Ul Hasan, Ramandeep Kaur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.12688v1 (`arXiv:2407.12688v1`); DOI: https://doi.org/10.1016/j.ffa.2025.102685; Finite Fields and Their Applications, Vol. 108, Article No. 102685, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All paper-specific declarations are exported via `Papers/arxiv_2407_12688.lean` strictly inside
`namespace Papers.arxiv_2407_12688`.

### Reusable Library Modules (`PaperLib`)

- `PaperLib.FieldTheory.PermutationPolynomial.LocalMethod`: Wu–Yuan local method over
  finite field extensions $\mathbb{F}_{q^n}/\mathbb{F}_q$ (generalizes Lemma 2.6).
- `PaperLib.FieldTheory.PermutationPolynomial.CompositionalInverse`: Explicit
  compositional inverse formula for local-method permutation polynomials (generalizes
  Proposition 4.1).
- `PaperLib.FieldTheory.PermutationPolynomial.Equivalence`: Linear equivalence,
  quasi-multiplicative (QM) equivalence, additive radicals, and subfield-homogeneity criteria.

### Paper Modules (`Papers/arxiv_2407_12688/`)

| Module | Paper Section / Results |
|:--- |:--- |
| `Preliminaries.lean` | Section 2: relative trace polynomial $\mathrm{Tr}_m^n$, base subfield $\mathbb{F}_{p^m} \subseteq \mathbb{F}_{p^n}$, $q$-linearized polynomials, $p$-adic valuation, Legendre symbol, unit circle $\mu_d$, cubic unit circle $\mu_{q^2+q+1}$, and Lemma 2.6 specialization. |
| `CubicClasses.lean` | Section 3 setup: $3 \times 3$ local-method matrices $D_1, D_2$, determinant formulas, and definitions of the six classes $f_1, \dots, f_6$ (`permPolyF1`–`permPolyF6`, Table 2). |
| `EvenCharacteristic.lean` | Section 3: Lemma 3.1, Lemma 3.2, Remark 3.3, Theorem 3.4 (class $f_1$ over $\mathbb{F}_{2^{3m}}$), and non-vacuity witnesses. |
| `OddAndArbitraryClasses.lean` | Section 3: Theorem 3.5 ($f_2$), Theorem 3.6 ($f_3$), Theorem 3.7 ($f_4$, including the `q ≡ 0 [MOD 3]` counterexample and adjusted formulation), Theorem 3.8 ($f_5$), Theorem 3.9 ($f_6$), and non-vacuity witnesses across $\mathbb{F}_{2^3}, \mathbb{F}_{3^3}, \mathbb{F}_{5^3}, \mathbb{F}_{7^3}$. |
| `CompositionalInverses.lean` | Section 4.1: Proposition 4.1, common-scalar counterexample, repaired cubic inverse formula, Table 1 column-shift and Column-1 entry counterexamples, and verified explicit compositional inverses for $f_1, \dots, f_6$. |
| `SelfInequivalence.lean` | Section 4.2.1: linear equivalence theorem and concrete counterexamples to the line-628 linear-inequivalence claim, concrete counterexamples to literal Proposition 4.4 at $k = 1$, $\mu_3$, $\mu_7$, and $(q-1)\mid(s-1)$, and the sharp repaired QM-inequivalence theorem (`not_isQMEquivalent_cubicTrace`). |
| `BinomialInequivalence.lean` | Section 4.2.2: Proposition 4.5 counterexample when $x \mapsto x^s$ is additive on $\mathbb{F}_q$ and sharp repaired linear inequivalence against permutation binomials $b X^s + c X^{p^i}$ for all six classes $f_1, \dots, f_6$. |
| `KnownClassTable3.lean` | Section 4.2.3 infrastructure: non-surjective additive-radical engine, base-$p$ digit-sum invariance, QM-inequivalence against $p$-linearized polynomials, cubic-trace QM decomposition lemmas, and all 18 Table 3 polynomial definitions at $\delta = 0$. |
| `KnownClassProp46.lean` | Section 4.2.3, Proposition 4.6 (Table 3 Rows 1–5): exponent-generality proof ($s = q - 2$), additive-$s$ counterexample over $\mathbb{F}_{3^6}$, sharp linear inequivalence across all five rows, $m \mid k$ QM-inequivalence engines, and trace-kernel monomial rigidity (`mem_pow_base_of_eval_eq_mul_pow_on_ker_trace`). |
| `KnownClassProp46QM.lean` | Section 4.2.3, Proposition 4.6 (Table 3 Rows 1–5): full all-$k$ QM-inequivalence theorems (`not_isQMEquivalent_cubicTrace_table3Row1`–`Row5`) with no divisibility or non-constancy hypotheses. |
| `KnownClassProp47.lean` | Section 4.2.3, Proposition 4.7 (Table 3 Row 6): linear and QM-equivalence counterexample at $a \in \mu_3 \setminus \{1\}$, linear-equivalence counterexample for $a \notin \mathbb{F}_q$ over $\mathbb{F}_{5^3}$, $(q-1)\mid(s-1)$ counterexample over $\mathbb{F}_{3^3}$, and sharp repaired QM-inequivalence (`not_isQMEquivalent_cubicTrace_table3Row6`). |
| `KnownClassProp48.lean` | Section 4.2.3, Proposition 4.8 (Table 3 Rows 7–10): degree-generality proof ($3 \mid m$), linear-equivalence counterexample against Row 8 at $m = 1, s = 2 > 1$, and sharp repaired linear and QM-inequivalence (`not_isLinearlyEquivalent_evenChar_table3Rows7To10`, `not_isQMEquivalent_evenChar_table3Rows7To10`). |
| `KnownClassProp49.lean` | Section 4.2.3, Proposition 4.9 (Table 3 Row 11): counterexamples via $d = q^2 = 49$ over $\mathbb{F}_{7^3}$ and $(q-1)\mid(s-1)$ over $\mathbb{F}_{3^3}$, and sharp repaired QM-inequivalence under pairwise distinct linear-part coefficients (`not_isQMEquivalent_cubicTrace_table3Row11`). |
| `KnownClassProps410And411.lean` | Section 4.2.3, Propositions 4.10–4.11 (Table 3 Rows 12–14 and 16–18) and the Row 15 Remark (`main.tex:784`): unconditional linear and QM-inequivalence for Rows 12–14, Row 16/17 additive-$s$ and Row 18 QM counterexamples, Rows 16–18 linear inequivalence and $m \mid k$ QM engines, and coefficient non-membership in $\mathbb{F}_q$ for Row 15. |
| `KnownClassProp411QM.lean` | Section 4.2.3, Proposition 4.11 (Table 3 Rows 17–18): full all-$k$ QM-inequivalence theorems (`not_isQMEquivalent_cubicTrace_table3Row17`, `not_isQMEquivalent_cubicTrace_table3Row18`) with no $m \mid k$ or $(q-1)\nmid(s-1)$ restrictions. |

## Verification

Build and check the full paper entrypoint and its supporting library modules:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2407_12688
lake exe axioms --module Papers.arxiv_2407_12688
```
