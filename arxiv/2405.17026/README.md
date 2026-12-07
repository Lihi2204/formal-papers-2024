# Word Maps, Polynomial Maps and Image Ratios (`arXiv:2405.17026v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Word maps, polynomial maps and image ratios* by Saikat Panja
(`arXiv:2405.17026v1`).

## Formalization Notes

All main theorems of Saikat Panja, *"Word maps, polynomial maps and image ratios"*
(`arXiv:2405.17026v1`), including Theorem 2.2, Remark 2.1, the
$6 \nmid M$ limit-point proposition, and Theorem 3.1, hold as stated and
are proved unconditionally under standard Lean axioms. During formalization of the compiled TeX
source (`arXiv:2405.17026v1`), five localized statement and proof-step discrepancies were
identified, verified with explicit counterexamples on canonical carriers, and repaired without
weakening any main conclusion.

---

### 1. Signed Exponents and Divisibility of the Cyclic Modulus (`sec-power-group.tex`, lines 10–12, `arXiv:2405.17026v1`)

- **Source text**: For $\omega \in F_n \setminus [F_n, F_n]$, lines 10–11 state that there exist
  integers $a_1, \ldots, a_n \ge 0$ and $\omega' \in [F_n, F_n]$ such that
  $\omega = x_1^{a_1} \cdots x_n^{a_n} \omega'$, and line 12 states that if
  $\gcd(a_1, \ldots, a_n) = a > 1$ then $\mu(\omega, (\mathbb{Z}/k\mathbb{Z})^t) = 1 / k^t$.
- **Note**:
  1. Because abelianization maps $F_n / [F_n, F_n]$ isomorphically onto $\mathbb{Z}^n$, the
     exponents $a_i \in \mathbb{Z}$ are uniquely determined and can be negative: for $n = 1$ and
     $\omega = x_1^{-2} \in F_1 \setminus [F_1, F_1]$, $[F_1, F_1] = \{1\}$ so $a_1 = -2 < 0$.
  2. In $\mu(\omega, (\mathbb{Z}/k\mathbb{Z})^t) = 1 / k^t$, the modulus $k \ge 1$ cannot be an
     arbitrary integer; it must divide every $a_i$ (for instance $k = a = \gcd(|a_1|, \ldots,
     |a_n|)$). For $\omega = x_1^2 \in F_1 \setminus [F_1, F_1]$ ($a = 2 > 1$), $k = 3$, and
     $t = 1$, squaring on $\mathbb{Z}/3\mathbb{Z}$ is bijective, so
     $\mu(x_1^2, \mathbb{Z}/3\mathbb{Z}) = 1 \ne 1 / 3$.
- **Lean counterexamples**:
  - `FreeGroup.not_exists_nat_pow_mul_mem_commutator_inv_sq`
    (`Papers/arxiv_2405_17026/GroupRatios.lean`)
  - `FreeGroup.imageRatio_powerWord_two_zmod_three` and
    `FreeGroup.imageRatio_powerWord_two_zmod_three_ne_one_div_three`
    (`Papers/arxiv_2405_17026/GroupRatios.lean`)
- **Amended statements**:
  - `FreeGroup.exists_abelianPrefix_mul_mem_commutator` (signed integer exponents $a_i \in
    \mathbb{Z}$),
  - `FreeGroup.imageRatio_pi_multiplicative_zmod_of_forall_dvd_exponentSum` and
    `FreeGroup.imageRatio_pi_multiplicative_zmod_exponentGcd` (when $k \mid a_i$ for all $i$, in
    particular $k = a$),
  - `FreeGroup.zero_mem_closure_imageRatioSet_of_one_lt_exponentGcd` ($0 \in
    \overline{\mathrm{R}(\omega)}$ whenever $a > 1$).

---

### 2. Identity Element in Engel Word Images on $\mathrm{SL}_2(q)$ (`sec-power-group.tex`, line 19, `arXiv:2405.17026v1`)

- **Source text**: Line 19 states that by Theorem A of Bandman–Garion–Grunewald (2012), for each
  $i \in \mathbb{N}$ there exists $q_0(i)$ such that for all prime powers $q \ge q_0(i)$,
  $e_i(\mathrm{SL}_2(q)) = \mathrm{SL}_2(q) \setminus \{\mathrm{Id}_2\}$.
- **Note**: Theorem A of Bandman–Garion–Grunewald (2012) establishes surjectivity of $e_i$
  on $\mathrm{PSL}_2(q)$ for sufficiently large $q$. In $\mathrm{SL}_2(q)$ (and in every group $G$),
  evaluating $e_i$ at $(\mathrm{Id}_2, \mathrm{Id}_2)$ yields $e_i(\mathrm{Id}_2, \mathrm{Id}_2) =
  \mathrm{Id}_2$, so $\mathrm{Id}_2 \in e_i(\mathrm{SL}_2(q))$ for all $q$ and no threshold
  $q_0(i)$ can satisfy $e_i(\mathrm{SL}_2(q)) = \mathrm{SL}_2(q) \setminus \{\mathrm{Id}_2\}$.
- **Lean counterexamples**:
  - `one_mem_range_engelCommutator` and `range_engelCommutator_ne_univ_diff_one`
    (`Papers/arxiv_2405_17026/EngelSL2.lean`)
  - `FreeGroup.wordImage_engelWord_ne_univ_diff_one` and
    `FreeGroup.not_exists_threshold_wordImage_engelWord_sl2_eq_univ_diff_one`
    (`Papers/arxiv_2405_17026/GroupRatios.lean`)
- **Amended statements**: Using Fricke's trace identity in characteristic $2$, every nonzero-trace
  matrix and the identity in $\mathrm{SL}_2(\mathbb{F}_{2^r})$ lie in
  $e_i(\mathrm{SL}_2(\mathbb{F}_{2^r}))$ for all $i \ge 1$
  (`Matrix.SpecialLinearGroup.natCard_range_engelCommutator_ge_charTwo`), giving
  $1 - 1 / (2^r - 1) \le \mu(e_i, \mathrm{SL}_2(\mathbb{F}_{2^r})) \le 1$ for $r \ge 2$
  (`FreeGroup.one_sub_inv_two_pow_sub_one_le_imageRatio_engelWord_sl2`) and proving Remark 2.1
  ($0, 1 \in \overline{\mathrm{R}(e_i)}$ for all $i \ge 1$,
  `FreeGroup.zero_and_one_mem_closure_imageRatioSet_engelWord`) unconditionally.

---

### 3. Companion-Matrix Sign Convention (`sec-power-group.tex`, lines 44–46; `sec-power-ring.tex`, lines 16–18, `arXiv:2405.17026v1`)

- **Source text**: The fourth family of conjugacy class representatives of $\mathrm{GL}_2(q)$ and
  $\mathrm{M}_2(2^r)$ is written as $\begin{pmatrix} 0 & \beta \\ 1 & -\alpha \end{pmatrix}$ for
  $\alpha, \beta$ with $t^2 - \alpha t + \beta$ irreducible.
- **Note**: The matrix $\begin{pmatrix} 0 & \beta \\ 1 & -\alpha \end{pmatrix}$ has
  characteristic polynomial $t^2 + \alpha t - \beta$ rather than $t^2 - \alpha t + \beta$. Over
  $\mathbb{F}_3$ with $(\alpha, \beta) = (0, 1)$, $t^2 + 1$ is irreducible in $\mathbb{F}_3[t]$,
  whereas $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{F}_3)$ has
  characteristic polynomial $t^2 - 1 = (t - 1)(t - 2)$ and is conjugate to $\mathrm{diag}(1, 2)$ in
  the split diagonal family.
- **Lean counterexample**:
  - `Matrix.GeneralLinearGroup.paperCompanionZModThree_isConj_diagonal`
    (`Papers/arxiv_2405_17026/MatrixPower.lean`)
- **Formalized statement**: Using the standard companion matrix
  $\begin{pmatrix} 0 & -\beta \\ 1 & \alpha \end{pmatrix}$ gives characteristic polynomial
  $t^2 - \alpha t + \beta$ (`Matrix.GeneralLinearGroup.isConj_fin_two_classification`), and the
  power-map image count $|\theta_M(\mathrm{GL}_2(q))| = (q^2 - 1)(q^2 - q) - (q - 1)(q^2 - 1)$
  (`Matrix.GeneralLinearGroup.natCard_range_pow_fin_two`) holds unchanged.

---

### 4. Cyclic Group Modulus in the Proof of Theorem 2.2 (`sec-power-group.tex`, line 76, `arXiv:2405.17026v1`)

- **Source text**: For $M = 2^a$ ($a \ge 1$) and $H_j = (\mathbb{Z}/2M\mathbb{Z})^j$, line 76
  states that $\mu(x^M, H_j) = 1 / 2^j$ for all $j \ge 1$.
- **Note**: On $\mathbb{Z}/2M\mathbb{Z}$, the image of $g \mapsto g^M$ (written additively as
  $x \mapsto Mx \bmod 2M$) is $\{0, M\}$, which has cardinality $2$, so
  $\mu(x^M, (\mathbb{Z}/2M\mathbb{Z})^j) = (2 / 2M)^j = 1 / M^j = 1 / 2^{aj}$. This equals
  $1 / 2^j$ when $a = 1$ ($M = 2$), whereas for $a = 2$ ($M = 4, j = 1$),
  $\mu(x^4, \mathbb{Z}/8\mathbb{Z}) = 1 / 4 \ne 1 / 2$.
- **Lean counterexample**:
  - `FreeGroup.imageRatio_powerWord_zmod_two_mul`,
    `FreeGroup.imageRatio_powerWord_four_zmod_eight`, and
    `FreeGroup.imageRatio_powerWord_four_zmod_eight_ne_one_div_two`
    (`Papers/arxiv_2405_17026/GroupRatios.lean`)
- **Amended statements**: Taking $(\mathbb{Z}/2\mathbb{Z})^j$ gives
  $\mu(x^M, (\mathbb{Z}/2\mathbb{Z})^j) = 1 / 2^j$ for every even $M$ and every $j \ge 0$
  (`FreeGroup.imageRatio_powerWord_pi_zmod_two`), and Theorem 2.2
  ($\overline{\mathrm{R}(x^{2^a})} = [0, 1]$ for all $a \ge 1$,
  `FreeGroup.closure_imageRatioSet_powerWord_two_pow`) holds exactly as stated.

---

### 5. Matrix-Ring Squaring Ratio and $\mathbb{F}_2$-Algebra Carrier in Section 3 (`sec-power-ring.tex`, lines 24 and 26, `arXiv:2405.17026v1`)

- **Source text**: Line 24 displays $\mu(x^2, \mathfrak{gl}_2(2^r)) = 1 - 1 / 2^r$, and line 26
  uses $\mu(x^2, (\mathbb{Z}/4\mathbb{Z})^n) = 1 / 2^n$ when deducing Theorem 3.1 for the category
  of finite $\mathbb{F}_2$-algebras.
- **Note**:
  1. In $\mathfrak{gl}_2(2^r) = \mathrm{M}_2(\mathbb{F}_{2^r})$, all matrices appear in the image of
     $B \mapsto B^2$ (and more generally $B \mapsto B^{2^a}$ for any $a \ge 1$) except the $2^r$
     conjugacy classes of Jordan blocks $\begin{pmatrix} \lambda & 1 \\ 0 & \lambda \end{pmatrix}$
     ($\lambda \in \mathbb{F}_{2^r}$), each of cardinality $2^{2r} - 1$. Subtracting
     $2^r(2^{2r} - 1) = 2^{3r} - 2^r$ from $|\mathrm{M}_2(\mathbb{F}_{2^r})| = 2^{4r}$ gives image
     size $2^{4r} - 2^{3r} + 2^r$ and exact image ratio
     $$\mu(x^2, \mathrm{M}_2(\mathbb{F}_{2^r})) = 1 - \frac{1}{2^r} + \frac{1}{2^{3r}} \ne 1 - \frac{1}{2^r}$$
     for every $r \ge 1$ (for $r = 1$, $10 / 16 = 5 / 8 \ne 1 / 2$).
  2. Although $\mu(x^2, (\mathbb{Z}/4\mathbb{Z})^n) = 1 / 2^n$ holds as a finite ring,
     $\mathbb{Z}/4\mathbb{Z}$ has characteristic $4$ and therefore admits no $\mathbb{F}_2$-algebra
     structure.
- **Lean counterexamples**:
  - `Matrix.natCard_range_sq_fin_two_zmod_two` (`Papers/arxiv_2405_17026/MatrixPower.lean`),
    `Polynomial.imageRatio_X_sq_matrix_zmod_two`, and
    `Polynomial.imageRatio_X_sq_matrix_galoisField_two_ne`
    (`Papers/arxiv_2405_17026/RingRatios.lean`)
  - `ZMod.isEmpty_algebra_two_four` (`Papers/arxiv_2405_17026/RingRatios.lean`)
- **Amended statements**:
  - `Polynomial.imageRatio_X_pow_two_pow_matrix_galoisField_two` and
    `Polynomial.imageRatio_X_sq_matrix_galoisField_two` ($1 - 1 / 2^r + 1 / 2^{3r}$ on
    $\mathrm{M}_2(\mathbb{F}_{2^r})$),
  - `Polynomial.imageRatio_X_sq_pi_zmod_four` (as a finite $\mathbb{Z}$-algebra) and
    `Polynomial.imageRatio_X_pow_two_pow_pi_dualNumber_zmod_two` ($1 / 2^n$ on the finite
    $\mathbb{F}_2$-algebras $\mathbb{F}_2[\varepsilon]^n$),
  - `Polynomial.closure_imageRatioSet_X_pow_two_pow` and
    `FreeAlgebra.closure_imageRatioSet_ι_pow_two_pow` (Theorem 3.1 for all $a \ge 2$, and
    generalized to all $a \ge 1$ in
    `Polynomial.closure_imageRatioSet_X_pow_two_pow_of_one_le` and
    `FreeAlgebra.closure_imageRatioSet_ι_pow_two_pow_of_one_le`).

## Source & Attribution

- **Title**: Word maps, polynomial maps and image ratios
- **Author**: Saikat Panja (Harish-Chandra Research Institute)
- **Copyright**: Copyright © 2024 Saikat Panja (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2405.17026v1](https://arxiv.org/abs/2405.17026v1), formalized from
  version `arXiv:2405.17026v1` (27 May 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind;
  see Section 5 of the CC BY 4.0 legal code
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2405_17026*` and
  the accompanying documentation (`README.md`) constitute an AI-generated formal
  adaptation of the mathematical definitions, statements, and proofs from `arXiv:2405.17026v1`. No
  endorsement by, or affiliation with, the original author is implied.

## Mathematical Overview & Scope

For a finite group $G$ and a word $\omega \in F_n$ on $n$ generators (or a finite associative
$R$-algebra $A$ and a polynomial $\omega$), evaluation induces $\widetilde{\omega} : G^n \to G$ with
image $\omega(G)$ and **image ratio**
$$\mu(\omega, G) = \frac{|\omega(G)|}{|G|} \in \left[\frac{1}{|G|}, 1\right].$$
Writing $\mathrm{R}_{\mathbf{C}}(\omega) = \{\mu(\omega, A) : A \in \mathbf{C}\}$, the paper studies
limit points and full-interval density $\overline{\mathrm{R}_{\mathbf{C}}(\omega)} = [0, 1]$ for
finite groups and finite $\mathbb{F}_2$-algebras.

Every formalizable result in `arXiv:2405.17026v1` is proved unconditionally in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or unproven
hypotheses:

1. **General image-ratio theory (`Defs.lean`)**: group word images, univariate and free-algebra
   polynomial images on associative $R$-algebras, invariance under isomorphisms and universe shifts,
   bounds $1 / |A| \le \mu(\omega, A) \le 1$, multiplicativity under direct products, and a
   general topological density theorem (`Set.closure_eq_Icc_of_mul_mem_of_tendsto_one`) showing that
   any multiplicative subsemigroup $S \subseteq [0, 1]$ containing a sequence $u_n < 1$ with
   $u_n \to 1$ has closure $\overline{S} = [0, 1]$.
2. **Engel words on $\mathrm{SL}_2$ (`EngelSL2.lean`, `GroupRatios.lean`)**: Fricke's trace
   identity on $\mathrm{SL}_2(R)$ and a characteristic-$2$ iterated commutator trace identity show
   directly that every nonzero-trace element of $\mathrm{SL}_2(\mathbb{F}_{2^r})$ belongs to the
   image of every left-normed Engel word $e_i$ ($i \ge 1$), giving
   $\mu(e_i, \mathrm{SL}_2(\mathbb{F}_{2^r})) \ge 1 - 1 / (2^r - 1) \to 1$ and proving Remark 2.1
   ($0, 1 \in \overline{\mathrm{R}(e_i)}$ for all $i \ge 1$) without external axioms.
3. **Power maps on $\mathrm{GL}_2(\mathbb{F}_q)$ and finite groups (`MatrixPower.lean`,
   `GroupRatios.lean`)**: conjugacy class representatives of $\mathrm{GL}_2(F)$, exact power-map
   image cardinality $(q^2 - 1)(q^2 - q) - (q - 1)(q^2 - 1)$ and ratio $1 - 1 / q$ whenever
   $p \mid M$ and $\gcd(q^2 - 1, M) = 1$, limit points $0, 1 \in \overline{\mathrm{R}(x^M)}$ (and
   full density $\overline{\mathrm{R}(x^M)} = [0, 1]$) for all $M \ge 2$ with $6 \nmid M$, and
   Theorem 2.2 ($\overline{\mathrm{R}(x^{2^a})} = [0, 1]$ for all $a \ge 1$).
4. **Power maps on $\mathrm{M}_2(\mathbb{F}_{2^r})$ and finite $\mathbb{F}_2$-algebras
   (`MatrixPower.lean`, `RingRatios.lean`)**: exact $2^a$-th power image cardinality
   $q^4 - q^3 + q$ and image ratio $1 - 1 / 2^r + 1 / 2^{3r}$ on $\mathrm{M}_2(\mathbb{F}_{2^r})$
   ($r \ge 1, a \ge 1$), dyadic ratios $1 / 2^n$ on $(\mathbb{Z}/4\mathbb{Z})^n$ (as finite rings)
   and $\mathbb{F}_2[\varepsilon]^n$ (as finite $\mathbb{F}_2$-algebras), and Theorem 3.1
   ($\overline{\mathrm{R}(x^{2^a})} = [0, 1]$ over finite associative $\mathbb{F}_2$-algebras for
   all $a \ge 2$, and more generally all $a \ge 1$).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2405_17026.lean` | Re-exports all modules for `arXiv:2405.17026v1` |
| Section 1 (`sec-intro.tex`) | `Papers/arxiv_2405_17026/Defs.lean` | `FreeGroup.imageRatio`, `FreeGroup.imageRatioSet`, `Polynomial.imageRatio`, `FreeAlgebra.imageRatio`, `Set.closure_eq_Icc_of_mul_mem_of_tendsto_one` |
| Section 2 — Engel words on $\mathrm{SL}_2$ (`sec-power-group.tex`) | `Papers/arxiv_2405_17026/EngelSL2.lean` | `Matrix.SpecialLinearGroup.trace_commutatorElement`, `Matrix.SpecialLinearGroup.natCard_range_engelCommutator_ge_charTwo` |
| Sections 2 & 3 — $\mathrm{GL}_2$ and $\mathrm{M}_2$ power images | `Papers/arxiv_2405_17026/MatrixPower.lean` | `Matrix.GeneralLinearGroup.isConj_fin_two_classification`, `Matrix.GeneralLinearGroup.notMem_range_pow_fin_two_iff_isConj_jordan`, `Matrix.GeneralLinearGroup.natCard_range_pow_fin_two`, `Matrix.exists_conj_fin_two_classification`, `Matrix.notMem_range_pow_two_pow_fin_two_iff_isConj_jordan`, `Matrix.natCard_range_pow_two_pow_fin_two` |
| Section 2 (`sec-power-group.tex`, Theorem 2.2) | `Papers/arxiv_2405_17026/GroupRatios.lean` | `FreeGroup.zero_mem_closure_imageRatioSet_of_mem_commutator`, `FreeGroup.zero_and_one_mem_closure_imageRatioSet_engelWord`, `FreeGroup.zero_and_one_mem_closure_imageRatioSet_powerWord_of_not_six_dvd`, `FreeGroup.closure_imageRatioSet_powerWord_two_pow` |
| Section 3 (`sec-power-ring.tex`, Theorem 3.1) | `Papers/arxiv_2405_17026/RingRatios.lean` | `Polynomial.imageRatio_X_sq_matrix_galoisField_two`, `Polynomial.closure_imageRatioSet_X_pow_two_pow`, `FreeAlgebra.closure_imageRatioSet_ι_pow_two_pow` |
