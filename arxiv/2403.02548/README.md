# The Least Primary Factor of the Multiplicative Group (`arXiv:2403.02548v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records compiled mathematical discrepancies identified in Greg Martin and Chau Nguyen, *The least primary factor of the multiplicative group*, `arXiv:2403.02548v1` (`main.tex`), together with the committed formal counterexamples and amended statements in `Papers/arxiv_2403_02548/`.

### 1. Formula for $\beta_{q^+}$ in `Definition 3.8` (`main.tex:336`)

- **Compiled statement**: `Definition 3.8` (`\label{beta_q definition}`, `main.tex:336`) prints
  $$\beta_{q^+} = \prod_{\ell \le q} \left(\frac{\ell - 2}{\ell - 1} + \frac{1}{\ell^{m(\ell, q)}(\ell - 1)}\right).$$
- **Note**: The product index and threshold exponent use $\ell \le q$ and $m(\ell, q)$ rather than $\ell < q^+$ and $m(\ell, q^+)$. At a composite prime power such as $q = 4$ (where $q^+ = 5$, $m(2, 4) = 1$, $m(2, 5) = 2$), the printed expression omits the increment in $m(2, \cdot)$ and evaluates to $1/3$, whereas $\beta_{4^+} = \beta_5 = 1/6$. Moreover, when $q$ is prime, $m(q, q)$ lies outside the domain $p < q$ of `Definition 3.2`.
- **Counterexample and formalization**: `Papers.arxiv_2403_02548.printed_beta_next_at_four_eq` and `printed_beta_next_ne_at_four` (`CharacterSums.lean`) prove that the printed formula evaluates to $1/3 \ne 1/6 = \beta_{4^+}$ at $q = 4$. The exact value $\beta_{q^+}$ is evaluated via `exponentBeta (nextPrimePower q)`, and the correct step ratios of `Remark 3.9` are proved in `exponentBeta_nextPrimePower_of_prime` and `exponentBeta_nextPrimePower_of_prime_pow`.

### 2. Omitted hypothesis $q \ge 3$ in `Theorem 1.3` (`main.tex:92`)

- **Compiled statement**: `Theorem 1.3` (`\label{main theorem}`, `main.tex:92–96`) states the asymptotic
  $$\#\mathcal{E}_q(x) = \frac{C_q x}{(\log x)^{1 - \beta_q}} + O_q\!\left(\frac{x}{(\log x)^{1 - \beta_{q^+}}}\right)$$
  "For all prime powers $q \le (\log x)^{1/3}$", while referencing `Definitions 3.8` and `3.13` (which require $q \ge 3$).
- **Note**: The prime power $q = 2$ is not excluded from the theorem statement. Extrapolating `Definitions 3.8` and `3.13` to $q = 2$ yields $Q_2 = 1$, $B_2 = 1$, $\beta_2 = 1$, $G_{\mathcal{B}_2}(1) = 1$, and $C_2 = 3/2$, which would predict $\#\mathcal{E}_2(x) = \frac{3}{2} x + O(x / (\log x)^{1/2})$. In reality, $\#\mathcal{E}_2(x) = \lfloor x \rfloor - \#\mathcal{A}_3(x) = x + O(x / (\log x)^{1/2})$.
- **Counterexample and formalization**: `Papers.arxiv_2403_02548.exponentBeta_two`, `leadingConst_two`, `exists_abs_card_excCountSet_two_sub_x_le`, and `not_theorem_main_at_two` (`Asymptotics.lean`) prove both the true asymptotic $\#\mathcal{E}_2(x) = x + O(x / (\log x)^{1/2})$ and the impossibility of the `Theorem 1.3` formula at $q = 2$. The amended theorem with $q \ge 3$ is proved in `theorem_main` and `theorem_main_of_le_log_cbrt`.

### 3. Overlapping-product exponents in $C_4$ and $C_5$ (`main.tex:110, 116, 618, 624, 712, 719`)

- **Compiled statement**: In `Theorem 1.4` (eqs. `(1.2)` and `(1.3)`, `main.tex:110, 116`) and the Section 7–8 proofs (`main.tex:618, 624, 712, 719`), the $L(1, \chi)$ products over the nested (overlapping) sets $\{\chi \ne \chi_0 : \chi_3 = \chi_0\} \subset \{\chi \ne \chi_0 : \chi_3^2 = \chi_0\} \subset \{\chi \ne \chi_0\}$ are written with exponents $(1/3, -1/6, 1/12)$ for $q = 4$ (modulo $36$) and $(1/6, -1/12, 1/24)$ for $q = 5$ (modulo $72$).
- **Note**: By `Lemma 6.3`, the character-sum exponent is $c(\chi) = 6 \cdot \mathbf{1}_{\chi_3 = \chi_0} - 3 \cdot \mathbf{1}_{\chi_3^2 = \chi_0} + 1$. Its values on the three disjoint strata are $4$ (when $\chi_3 = \chi_0$), $-2$ (when $\chi_3 \ne \chi_0, \chi_3^2 = \chi_0$), and $1$ (when $\chi_3^2 \ne \chi_0$). Dividing by $\varphi(36) = 12$ (resp. $\varphi(72) = 24$) yields exponents $(1/2, -1/4, 1/12)$ (resp. $(1/4, -1/8, 1/24)$) when the three products are indexed over the overlapping sets, or $(1/3, -1/6, 1/12)$ (resp. $(1/6, -1/12, 1/24)$) when indexed over the three pairwise disjoint strata. Using the disjoint-stratum exponents on the overlapping sets alters the net exponents on $\chi_3 = \chi_0$ and $\chi_3 \ne \chi_0, \chi_3^2 = \chi_0$.
- **Counterexample and formalization**:
  - For $q = 4$: `Papers.arxiv_2403_02548.printedLeadingConstFour_lt_leadingConst_four` (`EulerFactorsQ4.lean`) proves that the printed overlapping expression is strictly smaller than `leadingConst 4`. Both exact amended forms are proved in `leadingConst_four_eq` (overlapping, exponents $(1/2, -1/4, 1/12)$) and `leadingConst_four_disjoint_eq` (disjoint, exponents $(1/3, -1/6, 1/12)$).
  - For $q = 5$: `Papers.arxiv_2403_02548.leadingConst_five_lt_printedOverlapping` (`EulerFactorsQ5.lean`) proves that the printed overlapping character product strictly exceeds `leadingConst 5`, and `leadingConst_five_lt_printedLeadingConstFive` proves that the full printed expression in eq. `(1.3)` (combining Formalization notes 3 and 4) still strictly exceeds `leadingConst 5`. Both exact amended forms are proved in `leadingConst_five_eq` (overlapping, exponents $(1/4, -1/8, 1/24)$) and `leadingConst_five_disjoint_eq` (disjoint, exponents $(1/6, -1/12, 1/24)$).

### 4. Sign of the $(1 - p^{-2s})$ exponent at $p \equiv 41, 65 \pmod{72}$ (`main.tex:118, 671, 731`)

- **Compiled statement**: `Lemma 8.1` (`\label{AB5 lemma}`, `main.tex:671`) prints the Euler factor for $p \equiv 41, 65 \pmod{72}$ in $A_{\mathcal{B}_5}(s)$ as $(1 - p^{-6s})^4 (1 - p^{-2s})^{12}$, and eq. `(1.3)` (`main.tex:118`) and `main.tex:731` correspondingly print $(1 - p^{-6})^{1/6} (1 - p^{-2})^{1/2}$ in $A_{\mathcal{B}_5}(1)^{1/24}$ and $C_5$.
- **Note**: Since $41, 65 \in \mathcal{B}_5$ with subgroup image sizes $(k_1, k_2, k_3) = (1, 2, 6)$, the local factor in the proof's display (`main.tex:700`) is $(1 - p^{-s})^{-24} (1 - p^{-s})^{24} (1 - p^{-2s})^{-12} (1 - p^{-6s})^4 = (1 - p^{-6s})^4 (1 - p^{-2s})^{-12}$, giving $(1 - p^{-6})^{1/6} (1 - p^{-2})^{-1/2}$ after taking the $24$th root.
- **Counterexample and formalization**: `Papers.arxiv_2403_02548.printedEulerFactorFive_41_re_lt` and `printedEulerFactorFive_41_ne` (`EulerFactorsQ5.lean`) refute the printed local factor at $p = 41, s = 1$; `printedEulerProdMod72RootOne_lt_eulerProdMod72RootOne` and `printedEulerProdMod72RootOne_pow_24_lt_re_residuePrimeCorrection` refute the printed global Euler product at $s = 1$. The repaired `Lemma 8.1` is proved in `hasProd_residuePrimeCorrection_five` and `residuePrimeCorrection_five_eq`, and the repaired $24$th-root product at $s = 1$ in `hasProd_eulerProdMod72RootOne` and `eulerProdMod72RootOne_pow_24_eq`.

## Source & Attribution

- **Title**: *The least primary factor of the multiplicative group*
- **Author(s)**: Greg Martin, Chau Nguyen
- **Copyright**: Copyright © 2024 Greg Martin, Chau Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.02548 (`arXiv:2403.02548v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, lemmas, propositions, and theorems of Greg Martin and Chau Nguyen, *The least primary factor of the multiplicative group* (`arXiv:2403.02548v1`, single version), completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Let $S(n)$ denote the smallest prime-power factor appearing in the primary decomposition of the multiplicative group $M_n = (\mathbb{Z}/n\mathbb{Z})^\times$, and let $\mathcal{E}_q(x) = \{1 \le n \le x : S(n) = q\}$. The formalization establishes:

- the exact group-theoretic characterization of $S(n) \ne 2$ (`Lemma 2.1`) and $S(m) \ge q$ (`Proposition 3.6`);
- the Selberg--Delange asymptotic formula for integers with prime factors restricted to a nonempty set of reduced residue classes modulo $Q$ (proved from first principles under standard Lean axioms in `PaperLib.NumberTheory.SelbergDelange.*`), yielding `Lemma 2.4`, `Theorem 1.1`, `Proposition 3.11`, and `Theorem 1.3`;
- the CRT character-sum and subgroup-product machinery of Sections 4 and 6 (`Definition 3.13`, `Definition 6.1`, `Remark 6.2`, `Lemma 6.3`, `Lemma 6.4`);
- the explicit constant evaluations for $C_3$, repaired $C_4$, and repaired $C_5$ (`Sections 5, 7, 8` and `Theorem 1.4`), together with formal counterexamples and repairs for four minor discrepancies in `arXiv:2403.02548v1` (documented in `## Formalization Notes`).

Note on numerical prose: the decimal approximations $C_3 \approx 0.490694$, $C_4 \approx 0.4200344$, $C_5 \approx 0.2095134$, and the informal floating-point truncation prose in Sections 7–8 (citing Montgomery–Vaughan and Rosser–Schoenfeld for 7-digit software evaluation) are illustrative commentary outside the formal theorem statements; all exact algebraic and analytic formulas for $C_3, C_4, C_5$ are proved unconditionally.

## Module Map

- `Papers/arxiv_2403_02548.lean` — root umbrella exporting all paper modules.
- `Papers/arxiv_2403_02548/PrimaryFactor.lean` — `Definition 1.2` (`leastPrimaryFactor`, `excCountSet`), `Lemma 2.1`, `Definition 2.2`, `Lemma 2.3`, `Definition 3.1` (`nextPrimePower`, eq. `(3.1)`), `Definitions 3.2–3.3`, `Lemmas 3.4–3.5`, `Proposition 3.6`, `Remark 3.7`, and `Lemma 3.12`.
- `Papers/arxiv_2403_02548/CharacterSums.lean` — `Definition 3.8` (`modulusQ`, `residueCountB`, `allowedResidues`, `exponentBeta`, plus Note 1 counterexample `printed_beta_next_ne_at_four`), `Remark 3.9`, `Definition 6.1`, `Remark 6.2` (`crtUnitsEquiv`, `charComponent`, eq. `(6.1)`), `Lemma 6.3`, and `Lemma 6.4`.
- `Papers/arxiv_2403_02548/EulerFactors.lean` — `Definition 3.13` (`leadingConst`), Section 4 cofactor and correction identities (eqs. `(4.1)`–`(4.2)`), shared Euler-product helpers, and Section 5 evaluation of $A_{\mathcal{B}_3}(s)$, $G_{\mathcal{B}_3}(1)$, and $C_3$ (eqs. `(1.1)`, `(5.1)`, `(5.2)`).
- `Papers/arxiv_2403_02548/QuadChar24Bounds.lean` — explicit construction of the $8$ quadratic Dirichlet characters modulo $24$ and rigorous rational enclosures for $L(1, \chi)$ on the $7$ nonprincipal characters.
- `Papers/arxiv_2403_02548/EulerFactorsQ4.lean` — Section 7 ($q = 4$): `Lemma 7.1`, `Remark 7.2`, exact amended formulas for $G_{\mathcal{B}_4}(1)$ and $C_4$ (both overlapping and disjoint forms), and the Note 3 counterexample `printedLeadingConstFour_lt_leadingConst_four`.
- `Papers/arxiv_2403_02548/EulerFactorsQ5.lean` — Section 8 ($q = 5$): repaired `Lemma 8.1`, exact amended formulas for $G_{\mathcal{B}_5}(1)$ and $C_5$ (both overlapping and disjoint forms), and counterexamples for Note 4 (`printedEulerFactorFive_41_ne`, `printedEulerProdMod72RootOne_lt_eulerProdMod72RootOne`) and Note 3 / eq. `(1.3)` (`leadingConst_five_lt_printedOverlapping`, `leadingConst_five_lt_printedLeadingConstFive`).
- `Papers/arxiv_2403_02548/Asymptotics.lean` — `Definition 3.10` bridge, `Lemma 2.4`, `Theorem 1.1` (`theorem_exceptions`, `theorem_exceptions_sharp`), `Proposition 3.11`, `Theorem 1.3` (`theorem_main`, `theorem_main_of_le_log_cbrt`), and the $q = 2$ companion asymptotic and Note 2 counterexample (`not_theorem_main_at_two`).
- `Papers/arxiv_2403_02548/MainTheorems.lean` — `Theorem 1.4` (`theorem_q345`, combining the $q = 3, 4, 5$ asymptotics with the exact constants $C_3$, repaired $C_4$, and repaired $C_5$) and concrete non-vacuity witnesses (`leastPrimaryFactor_witnesses`).

## Supporting `PaperLib` Modules

The paper-independent Selberg--Delange analytic machinery used by `Asymptotics.lean` and `EulerFactors*.lean` is formalized under standard Lean axioms in:

- `PaperLib.NumberTheory.SelbergDelange.KeyholeTransfer` — keyhole contour shift and iterated monotone Tauberian differencing.
- `PaperLib.NumberTheory.SelbergDelange.RieszPerron` — holomorphic logarithms on open rectangles and Riesz-mean Perron inversion.
- `PaperLib.NumberTheory.SelbergDelange.RieszTransfer` — general Selberg--Delange transfer theorem.
- `PaperLib.NumberTheory.SelbergDelange.ResidueClassEuler` — Euler-product cofactors $F_{\mathcal{B}}(s)$, $A_{\mathcal{B}}(s)$, $G_{\mathcal{B}}(s)$, and $G_{\mathcal{B}}(1)$ for primes in residue classes.
- `PaperLib.NumberTheory.SelbergDelange.ResidueClassPrimes` — sharp asymptotic count for integers with prime factors restricted to reduced residue classes modulo $Q$.
