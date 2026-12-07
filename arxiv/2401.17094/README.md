# Constructing Rotatable Permutations of $\mathbb{F}_{2^m}^3$ with $3$-Homogeneous Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **`arXiv:2401.17094v1`** (`arXiv:2401.17094`).

## Source & Attribution

- **Title**: *Constructing rotatable permutations of $\mathbb{F}_{2^m}^3$ with $3$-homogeneous functions*
- **Author(s)**: Yunwen Chi, Kangquan Li, Longjiang Qu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2401.17094 (`arXiv:2401.17094v1`, submitted January 30, 2024); arXiv math.CO (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, preliminary lemma, proposition, theorem, and example from Sections 1–3 of `arXiv:2401.17094v1` is formalized inside `namespace Papers.arxiv_2401_17094` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external axioms and zero open-conjecture hypotheses.

Reusable finite-field prerequisites—binary trace identities, additive character orthogonality, characteristic-$2$ quadratic solvability, the Berlekamp–Rumsey–Solomon depressed-cubic unique-root criterion, odd-degree cube monomial permutations, and quasi-multiplicative polynomial equivalence (`Polynomial.IsQMEquivalent` and `Polynomial.IsQMEquivalentMod`)—are formalized in `PaperLib/FieldTheory/Finite/CharTwoCubic.lean`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2401_17094.lean` | Top-level umbrella exporting all modules of the formalization. |
| `Papers/arxiv_2401_17094/Defs.lean` | Section 1–2 definitions and lemmas: multivariate $d$-homogeneity (`IsEvalHomogeneous`, `MvPolynomial.IsHomogeneous`), cyclic shifts and rotatable maps (`cyclicShift`, `cyclicShiftIter`, `IsRotatable`, `rotatableTriple`, `cubicTemplate`, `cubicTemplatePoly`), `GaloisField 2 m` trace and quadratic/cubic root specializations (`absTrace`, `not_exists_quad_root_iff_absTrace_ne_zero`, `existsUnique_cubic_root_iff_absTrace_ne_zero`), Sylvester matrices and resultants (`sylvesterMatrix`, `sylvesterResultant`, `resultantY`) bridged to `Polynomial.sylvester` and `Polynomial.resultant`, permutability equivalences, and the $\gcd(d, q - 1) \neq 1$ homogeneity obstruction. |
| `Papers/arxiv_2401_17094/CubicResultantClass.lean` | Theorem 3.1: first infinite class $f_1(x, y, z) = x^3 + y^3 + x^2 z + x y^2 + y z^2$ via linear reduction $\phi$, exact Sylvester resultants $R_x(P_1, P_3)$ and $R_z(g, P_2)$, and depressed-cubic uniqueness (`bijective_cubicClass1Map_of_odd_finrank`, `bijective_cubicClass1Map_galoisField`, `bijective_cubicClass1VecMap_galoisField`). |
| `Papers/arxiv_2401_17094/ExponentialSumClass.lean` | Theorem 3.2: second infinite class $f_2(x, y, z) = x^3 + x^2 y + x y^2 + x^2 z + y z^2$ via difference equations, exact Sylvester resultant $R_x(Q_1, Q_2) = (a + b)^2 E_{a,b}(y, z)$, and binary trace character sums (`bijective_cubicClass2Map_of_odd_finrank`, `bijective_cubicClass2Map_galoisField`, `bijective_cubicClass2VecMap_galoisField`). |
| `Papers/arxiv_2401_17094/RotationEliminationClasses.lean` | Theorems 3.3–3.5: third ($x^3 + y z^2 + y^2 z$), fourth ($x^3 + y^3 + x^2 y + x^2 z + y z^2$), and fifth ($x^3 + x^2 y + x y^2 + x^2 z + x z^2$) infinite classes via explicit two-sided rotation-elimination inverses (`cubicClass3Inv`, `cubicClass4Inv`, `cubicClass5Inv`). |
| `Papers/arxiv_2401_17094/UnivarRepresentation.lean` | Section 3 univariate polynomial representation over cubic extensions $L / K$: power bases $\{1, \omega, \omega^2\}$, Vandermonde coordinate polynomials (`coordPolyX`, `coordPolyY`, `coordPolyZ`), `associatedUnivarPoly` and `associatedReducedPoly`, bijectivity equivalence (`isPermutation_associatedReducedPoly_iff`), and $9$-term matrix factorization (`coeffPairMatrix`, `scaledUnivarCoeff_row_col_ne_zero`). |
| `Papers/arxiv_2401_17094/UnivarElimination.lean` | Binary coefficient vectors `class1Coeffs`–`class5Coeffs`, odd-degree characteristic-$2$ root obstructions, and bivariate elimination proving $\lvert \mathrm{supp}(F') \rvert \ge 4$ for all five classes when $\lvert K \rvert \ge 4$ (`four_le_card_support_class1`–`four_le_card_support_class5`). |
| `Papers/arxiv_2401_17094/QMInequivalence.lean` | Section 3 univariate permutation polynomials (`isPermutation_associatedReducedPoly_class1`–`5`), QM-inequivalence to all trinomials for odd $m \ge 3$ ($q = 2^m \ge 4$) (`not_isQMEquivalent_trinomial_class1`–`5`), complete $m = 1$ ($\mathbb{F}_8 / \mathbb{F}_2$) boundary classification, and analysis and repair of Example 1 on $\mathbb{F}_{2^9}$. |

## Formalization Notes

Four minor proof-display and boundary-case discrepancies in `arXiv:2401.17094v1` were identified and resolved with compiling witnesses and repaired statements in `namespace Papers.arxiv_2401_17094`. All five main permutation theorems of Section 3 hold as stated for every odd positive integer $m$.

1. **Theorem 3.3 Case 2 subcase split**: the displayed inverse formula for $b \neq c$ divides by $(a + c)^3 + (b + c)^3$, which vanishes when $a = b$ (`exists_cubicClass3_case2_denom_zero`); `cubicClass3Inv` adds the $a = b$ branch to give a total two-sided inverse.
2. **Theorem 3.4 generic-branch denominator**: the final display for $(x, y, z)$ prints $(a + c)^3 + (b + c)^3$ instead of $(a + b)^3 + (a + c)^3$ (`exists_cubicClass4PaperFormula_counterexample`); `cubicClass4Inv` uses $(a + b)^3 + (a + c)^3$.
3. **Section 3 QM-inequivalence at the $m = 1$ boundary**: the statement that the associated permutation polynomials over $\mathbb{F}_{2^{3m}}$ have more than three terms holds for all five classes for every odd $m \ge 3$ ($q = 2^m \ge 4$) and for Classes 1 and 4 at $m = 1$ ($6$ terms), whereas at $m = 1$ ($\mathbb{F}_8 / \mathbb{F}_2$) Classes 3 and 5 reduce to $X$ and Class 2 reduces to $X^4 + X^5 + X^6$ when $1 + \omega^2 + \omega^3 = 0$ (`exists_basis_isTrinomial_class2_galoisField_two_three`).
4. **Section 3, Example 1**: the printed $8$-term polynomial `example1PrintedPoly` over $\mathbb{F}_{2^9}$ has support $\{3, 4, 5, 6, 8, 9, 10, 12\}$ rather than exponents of the form $8^i + 2 \cdot 8^j$ and differs functionally from the true associated polynomial of Class 3 (`exists_eval_example1PrintedPoly_ne_galoisField_two_nine`), while the true associated polynomial on $\mathbb{F}_{2^9}$ satisfies all stated permutation and QM-inequivalence properties (`example1_repaired_galoisField_two_nine`).

### 1. Omitted $a = b$ Subcase in Case 2 of the Third Class (`main.tex`, Theorem 3.3, lines 749–764)

- **Compiled location**: Section 3, proof of the third infinite class (Theorem 3.3), Case 2 ($b \neq c$), lines 749–764 of `main.tex` (`arXiv:2401.17094v1`).
- **Discrepancy**: In Case 2 ($b \neq c$), the displayed solution formula on lines 760–763 writes
  $$x = d + \left[\frac{(a + b)(b + c)^3}{(a + c)^3 + (b + c)^3}\right]^{1/3}$$
  (and similarly for $y, z$). When $b \neq c$ and $a = b$ (for instance $(a, b, c) = (0, 0, 1) = F(0, 0, 1)$ on $\mathbb{F}_{2^3}^3$), $(a + c)^3 + (b + c)^3 = 0$ in characteristic $2$, so the displayed denominator vanishes.
- **Witness & repair**: `exists_cubicClass3_case2_denom_zero` in `RotationEliminationClasses.lean` exhibits $(a, b, c) \in \mathbb{F}_{2^3}^3$ with $b \neq c$ and $(a + c)^3 + (b + c)^3 = 0$. Splitting out the $a = b$ subcase ($X = Y = (a + c)^{1/3}$, giving $(d + (a + c)^{1/3}, d + (a + c)^{1/3}, d)$) yields the total two-sided inverse `cubicClass3Inv` (`cubicClass3Map_inv`, `cubicClass3Inv_map`), confirming `bijective_cubicClass3Map_galoisField` for all odd $m$.

### 2. Printed Denominator in the Generic Branch of the Fourth Class (`main.tex`, Theorem 3.4, lines 879–881)

- **Compiled location**: Section 3, proof of the fourth infinite class (Theorem 3.4), Case 2 ($a \neq b$ and $b + c \neq 0$), lines 879–881 of `main.tex` (`arXiv:2401.17094v1`).
- **Discrepancy**: Line 858 derives $X = \frac{(a + b)(b + c)^{1/3}}{[(a + b)^3 + (a + c)^3]^{1/3}}$ with denominator $(a + b)^3 + (a + c)^3$, whereas lines 879–881 print the cube-root term in $(x, y, z)$ with denominator $(a + c)^3 + (b + c)^3$:
  $$\left[\frac{b(a + c)^3 + (a + b)^2(c^2 + a b)}{(a + c)^3 + (b + c)^3}\right]^{1/3}.$$
- **Counterexample & repair**: `exists_cubicClass4PaperFormula_counterexample` in `RotationEliminationClasses.lean` exhibits $p \in \mathbb{F}_{2^3}^3$ whose image $(a, b, c) = F_4(p)$ satisfies all generic-branch conditions $a \neq b$, $b + c \neq 0$, and $(a + c)^3 + (b + c)^3 \neq 0$, yet `cubicClass4PaperFormula` does not invert $F_4$ at $(a, b, c)$. Using the consistent denominator $(a + b)^3 + (a + c)^3$ from line 858 defines `cubicClass4Inv`, which is proved to be the two-sided inverse (`cubicClass4Map_inv`, `cubicClass4Inv_map`), establishing `bijective_cubicClass4Map_galoisField` for all odd $m$.

### 3. $m = 1$ ($\mathbb{F}_8 / \mathbb{F}_2$) Boundary in QM-Inequivalence to Trinomials (`main.tex`, Section 3, line 999)

- **Compiled location**: Section 3, line 999 (and Section 1, line 160) of `main.tex` (`arXiv:2401.17094v1`).
- **Discrepancy**: All five theorems in Section 3 assume only that $m$ is odd (which includes $m = 1$), and line 999 states without restricting $m \ge 3$ that the corresponding univariate permutation polynomials over $\mathbb{F}_{2^{3m}}$ of the five classes are QM-inequivalent to permutation trinomials because they have more than three terms. At $m = 1$ ($K = \mathbb{F}_2$, $L = \mathbb{F}_8$), $x^2 = x$ on $\mathbb{F}_2$ causes term cancellation modulo $X^8 - X$:
  - Classes 3 and 5 reduce to the monomial $X$ ($1$ term) for every $\mathbb{F}_2$-power basis $\{1, \omega, \omega^2\}$ of $\mathbb{F}_8$ (`associatedReducedPoly_class3_card_two`, `associatedReducedPoly_class5_card_two` in `QMInequivalence.lean`).
  - Class 2 reduces to the permutation trinomial $X^4 + X^5 + X^6$ ($3$ terms) whenever $1 + \omega^2 + \omega^3 = 0$, and is therefore itself a permutation trinomial and QM-equivalent to a permutation trinomial (`associatedReducedPoly_class2_card_two_trinomial`, `exists_basis_isTrinomial_and_isQMEquivalent_class2_card_two`, `exists_basis_isTrinomial_class2_galoisField_two_three`).
- **Sharp repair**: For all odd $m \ge 3$ ($q = \lvert K \rvert \ge 4$), all five classes have reduced support cardinality $\ge 4$ (`four_le_card_support_class1`–`5` in `UnivarElimination.lean`) and are neither `IsQMEquivalent` nor `IsQMEquivalentMod` to any trinomial (`not_isQMEquivalent_trinomial_class1`–`5` and `not_isQMEquivalent_trinomial_class1_galoisField`–`5` in `QMInequivalence.lean`). In addition, at $m = 1$ ($\lvert K \rvert = 2$), Classes 1 and 4 still have exact support cardinality $6$ for every power basis (`card_support_class1_card_two`, `card_support_class4_card_two`) and remain QM-inequivalent to all polynomials with at most $3$ terms (`not_isQMEquivalent_atMostTrinomial_class1_card_two`, `not_isQMEquivalent_atMostTrinomial_class4_card_two`).

### 4. Printed Univariate Polynomial in Example 1 (`main.tex`, Section 3, lines 1001–1003)

- **Compiled location**: Section 3, Example 1, lines 1001–1003 of `main.tex` (`arXiv:2401.17094v1`).
- **Discrepancy**: For Class 3 on $\mathbb{F}_{2^3}^3$, Example 1 prints the corresponding permutation polynomial over $\mathbb{F}_{2^9}$ as
  $$F'(x) = \omega^{31} x^{12} + \omega^{213} x^{10} + \omega^{104} x^9 + \omega^{320} x^8 + \omega^{487} x^6 + \omega^{240} x^5 + \omega^{238} x^4 + \omega^{435} x^3.$$
  Under the coordinate extraction of Section 3 (lines 967–968) with $q = 2^3 = 8$, every monomial of the true reduced polynomial of a $3$-homogeneous function on $\mathbb{F}_{2^3}^3$ has exponent $8^i + 2 \cdot 8^j \in \{3, 10, 17, 24, 66, 80, 129, 136, 192\}$ (`mem_support_associatedReducedPoly_imp` in `UnivarRepresentation.lean`), whereas the printed exponents $\{3, 4, 5, 6, 8, 9, 10, 12\}$ arise from $2^i + 2 \cdot 2^j$ ($q = 2$). In particular, the coefficient of $x^{12}$ in the true reduced polynomial vanishes while in `example1PrintedPoly` it equals $\omega^{31} \neq 0$.
- **Counterexample & repair**: `exists_eval_example1PrintedPoly_ne_associatedReducedPoly` and `exists_eval_example1PrintedPoly_ne_galoisField_two_nine` in `QMInequivalence.lean` prove that `example1PrintedPoly ω` disagrees as a function on $\mathbb{F}_{2^9}$ with the true `associatedReducedPoly` of Class 3 for every $\mathbb{F}_{2^3}$-power basis $\{1, \omega, \omega^2\}$ of $\mathbb{F}_{2^9}$. `example1_repaired_galoisField_two_nine` proves the qualitative conclusion of Example 1 for the true associated reduced polynomial on $\mathbb{F}_{2^9}$: it is a permutation polynomial, has at least $4$ nonzero terms, and is QM-inequivalent (both unreduced and modulo $X^{512} - X$) to every trinomial over $\mathbb{F}_{2^9}$.
