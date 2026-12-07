# Arithmetic Properties of MacMahon-Type Sums of Divisors (`arXiv:2411.11404`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of James A. Sellers and Roberto Tauraso, *"Arithmetic properties of MacMahon-type sums of divisors"* (`arXiv:2411.11404`), proving all compiled identities, auxiliary partition/divisibility results, Ramanujan-type congruences for $MO(a, t; n)$ across $a \in \{1, -1, 2, -2, 0\}$, and the Appendix congruence $\overline{B}_3(15n + 7) \equiv 0 \pmod{5}$ under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero extra axioms.

## Formalization Notes

The notes below record minor discrepancies encountered in the compiled LaTeX source
`main.tex` (`arXiv:2411.11404`) during formalization, together with
explicit Lean 4 counterexamples and amended statements.

1. **Missing alternating sign $(-1)^k$ in `\eqref{idp2}` (`main.tex`, line 432)**:
   - *Source statement*: Displays
     $$MO(2, t; N) = \sum_{k + \binom{n+1}{2} = N} \mathrm{pod}(k) \cdot c_n(2, t),$$
     omitting the factor $(-1)^k$ from $\sum_{k \ge 0} b_k(2) q^k = \sum_{k \ge 0} (-1)^k \mathrm{pod}(k) q^k$ (line 426; the proofs on lines 455, 464, 496, and 505 include $(-1)^k$).
   - *Counterexamples*: At $(t, N) = (0, 1)$, $MO(2, 0; 1) = 0$ whereas the unsigned sum equals $2$ (`Papers.arxiv_2411_11404.erratum_idp2_missing_sign_at_zero_one`); at $(t, N) = (1, 2)$, $MO(2, 1; 2) = -1$ whereas the unsigned sum equals $1$ (`Papers.arxiv_2411_11404.erratum_idp2_missing_sign_at_one_two`, in `Papers/arxiv_2411_11404/ProductIdentity.lean`).
   - *Amended statement*: `Papers.arxiv_2411_11404.macMahonCoeff_two_eq_sum` inserts $(-1)^k$ inside the sum.

2. **Misprinted summation index $\binom{n+t}{2t}$ in the proof of `\label{MO2}` (`main.tex`, line 464)**:
   - *Source statement*: The displayed congruence for the second part of Theorem `\label{MO2}` reads
     $$MO(2, 9J + 7; 27N) \equiv \sum_{k + \binom{n+t}{2t} = 27N} (-1)^k \mathrm{pod}(k) \cdot c_n(2, 9J + 7) \equiv 0 \pmod{3},$$
     writing $\binom{n+t}{2t}$ in the summation index instead of $\binom{n+1}{2}$ (lines 465–467 apply $\binom{n+1}{2} \equiv 1 \pmod{27}$).
   - *Counterexample*: At $(J, N) = (0, 26)$ ($t = 7$, $27N = 702$), the finite sum over $k + \binom{n+7}{14} = 702$ satisfies $\sum (-1)^k \mathrm{pod}(k) c_n(2, 7) \equiv 1 \not\equiv 0 \pmod{3}$ (`Papers.arxiv_2411_11404.erratum_mo2_misprinted_index_mod_three` and `Papers.arxiv_2411_11404.erratum_mo2_misprinted_index_not_mod_three` in `Papers/arxiv_2411_11404/CongruencesCaseTwoNegTwoZero.lean`).
   - *Amended statement*: `Papers.arxiv_2411_11404.macMahonCoeff_two_nine_mul_add_seven_twenty_seven_mul` proves the congruence using the corrected index $k + \binom{n+1}{2} = 27N$.

3. **Fixed modulus $11$ in the Remark after `\label{MOm211}` (`main.tex`, line 574)**:
   - *Source statement*: For an arbitrary odd prime $p$, the remark writes the hypothesis as $t \equiv p - 1 \pmod{11}$ (and $c_n(-2, t) \not\equiv 0 \pmod{p} \implies n \equiv 0, p - 1 \pmod{p}$) rather than $t \equiv p - 1 \pmod{p}$.
   - *Counterexample*: At $(p, t, n) = (3, 13, 13)$, $t \equiv 2 \equiv 3 - 1 \pmod{11}$ and $c_{13}(-2, 13) = 1 \not\equiv 0 \pmod{3}$, while $13 \equiv 1 \notin \{0, 2\} \pmod{3}$ (`Papers.arxiv_2411_11404.erratum_remark_neg_two_mod_eleven_false` in `Papers/arxiv_2411_11404/CoefficientCongruences.lean`).
   - *Amended statement*: `Papers.arxiv_2411_11404.prime_dvd_macMahonC_neg_two_pred` replaces $\pmod{11}$ with $\pmod{p}$.

4. **Misprinted parameter $11J + 7$ in the Remark after `\label{MOm211}` (`main.tex`, line 580)**:
   - *Source statement*: In the displayed expansion of $MO(-2, 11J + 10; 11N + 7)$, the second factor in the sum is written as $c_n(-2, 11J + 7)$ instead of $c_n(-2, 11J + 10)$.
   - *Counterexample*: At $(J, N) = (0, 2)$ ($11N + 7 = 29$), $MO(-2, 10; 29) = 0$, whereas $\sum_{k + \binom{n+1}{2} = 29} p_{-3}(k)\, c_n(-2, 7) = 3 \not\equiv 0 \pmod{11}$ (`Papers.arxiv_2411_11404.erratum_remark_neg_two_eleven_mul_add_seven_rhs_false` and `Papers.arxiv_2411_11404.erratum_remark_neg_two_eleven_mul_add_seven_mod_eleven_false` in `Papers/arxiv_2411_11404/CongruencesCaseTwoNegTwoZero.lean`).
   - *Amended statement*: `Papers.arxiv_2411_11404.macMahonCoeff_neg_two_eleven_mul_add_ten_eleven_mul_add_seven`.

5. **Prime-square vs. prime non-divisibility premises in the proof of `\label{MOm225}` (`main.tex`, lines 627–628 and 639–640)**:
   - *Source statement*: In the $p = 5$ and $p = 7$ specializations of the general criterion on line 623, the proof writes $c_n(-2, t) \not\equiv 0 \pmod{25}$ (for $t \equiv 24 \pmod{25}$) and $c_n(-2, t) \not\equiv 0 \pmod{49}$ (for $t \equiv 48 \pmod{49}$), whereas the valid hypotheses are $c_n(-2, t) \not\equiv 0 \pmod{5}$ and $c_n(-2, t) \not\equiv 0 \pmod{7}$.
   - *Counterexamples*: At $(t, n) = (24, 29)$, $25 \nmid c_{29}(-2, 24)$ yet $29 \equiv 4 \notin \{0, 24\} \pmod{25}$ (`Papers.arxiv_2411_11404.erratum_neg_two_mod_twenty_five_false`, `erratum_neg_two_mod_twenty_five_implication_false`); at $(t, n) = (48, 55)$, $49 \nmid c_{55}(-2, 48)$ yet $55 \equiv 6 \notin \{0, 48\} \pmod{49}$ (`Papers.arxiv_2411_11404.erratum_neg_two_mod_forty_nine_false`, `erratum_neg_two_mod_forty_nine_implication_false`), in `Papers/arxiv_2411_11404/CoefficientCongruences.lean`.
   - *Amended statement*: `Papers.arxiv_2411_11404.prime_dvd_macMahonC_neg_two_sq_pred` proves the implication under the sharp hypothesis $p \nmid c_n(-2, t)$.

## Source & Attribution

- **Title**: *Arithmetic properties of MacMahon-type sums of divisors*
- **Author(s)**: James A. Sellers, Roberto Tauraso
- **Copyright**: Copyright © 2025 James A. Sellers, Roberto Tauraso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.11404 (`arXiv:2411.11404v2`); DOI: https://doi.org/10.1007/s11139-025-01097-4; *The Ramanujan Journal*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace isolation**: Every paper-specific definition, lemma, theorem, and counterexample resides strictly inside `namespace Papers.arxiv_2411_11404`.
- **Formalization notes**: Five minor printed formulas/modulus statements in `main.tex` are disproved on concrete witnesses and paired with sharp amended theorems in `## Formalization Notes`.

## Module Map

### `Papers/arxiv_2411_11404/` (`Papers.arxiv_2411_11404`)

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2411_11404` | Public umbrella re-exporting all paper modules |
| `CoefficientTable` | Definitions of $U_t(a, q)$, $MO(a, t; n)$, $c_n(a, t)$, $\sum c_n(a, t) q^{n(n+1)/2}$, all five table formulas, $MO(-2, 1; n) = \sigma(n)$, and Section 2 mod-$2$/mod-$3$ equivalences |
| `ProductIdentity` | Product identity `\eqref{idofU}`, prefactor identifications for $a \in \{1, -1, 2, -2, 0\}$, convolutions (`idp1`, `idm1`, signed `idp2`, `idm2`, `id0`), `\eqref{idp2}` counterexamples, and `\eqref{1_t_3n2}`, `\eqref{1_3_3n1}` |
| `DivisorFormulas` | Eisenstein differential equations, $8\,MO(-2, 2; n)$ and $1920\,MO(-2, 3; n)$ divisor-sum formulas, and Section 2 congruences mod $5$ and mod $7$ |
| `CoefficientCongruences` | Lucas and Frobenius divisibility lemmas for $c_n(a, t)$ across Sections 3–7, plus Section 6 modulus counterexamples |
| `PodCongruences` | Reciprocity $\mathrm{pod}(X)\psi(-X) = 1$, mod-$3$ congruence $\mathrm{pod}(27k + 26) \equiv 0 \pmod 3$, and Cui–Gu–Ma mod-$5$ congruences $\mathrm{pod}(625k + 172), \mathrm{pod}(625k + 297) \equiv 0 \pmod 5$ |
| `AppendixModFive` | Section 8 Appendix proof of $\overline{B}_3(15n + 7) \equiv 0 \pmod{5}$ via Hirschhorn–Sellers $\overline{p}(3n + 1)$, Ballantine–Merca's bridge, and Lemke Oliver's eta-quotient identity |
| `CongruencesCaseTwoNegTwoZero` | Section 2 `\label{AATConjecture}` and AOS Theorems 1.5–1.6 ($a = -2$), Section 5 ($a = 2$), Section 6 ($a = -2$), Section 7 ($a = 0$), and proof-index counterexamples |
| `CongruencesCaseOneAndNegOne` | Section 3 ($a = 1$) and Section 4 ($a = -1$) congruence families |

### Reusable `PaperLib` Modules Built on `Mathlib` and `TauCeti`

| Module | Reusable Theory |
|:--- |:--- |
| `PaperLib.Combinatorics.Enumerative.ColoredPartitionCongruence` | Constant-weight colored partition series $P_{-r, R}(X) = P_R(X)^r$, Ramanujan's $p(n)$ congruences mod $5$ and mod $7$, and $p_{-3}(n)$ congruences mod $3$ and mod $9$ |
| `PaperLib.Combinatorics.Overpartition.AlmostRegular` | Almost $k$-regular overpartitions $\overline{B}_k(n)$, generating series bridges, and Ballantine–Merca congruences for $\overline{B}_3$ mod $2$ and mod $4$ |
| `PaperLib.NumberTheory.ModularForms.LevelOneCongruence` | Level-one modular form congruences and rational Eisenstein bridges yielding $p(11N + 6) \equiv 0 \pmod{11}$, $p_{-3}(11N + 7) \equiv 0 \pmod{11}$, and $p_{-3}(17N + 15) \equiv 0 \pmod{17}$ |
| `PaperLib.NumberTheory.QSeries.PentagonalDissection` | Saikia–Boruah congruences $p_{-3}(25N + 22) \equiv 0 \pmod 5$ and $p_{-3}(49N + 7M + 1) \equiv 0 \pmod 7$ |
| `PaperLib.NumberTheory.QSeries.QuintupleProduct` | Shifted Jacobi triple product and Watson's quintuple product identity |
| `PaperLib.NumberTheory.QSeries.CubicTheta` | $3$-dissection of $\varphi(q)$ and Lemke Oliver's eta-quotient theta identities |
| `PaperLib.NumberTheory.QSeries.QuarticTheta` | Quartic identity $\varphi(q)^4 = \varphi(q^3)^4 + 8 q \varphi(q^3) X(q)^3$ via Lipschitz quaternions |

## Source-to-Lean Correspondence (`main.tex`)

- **Section 1** (`defofU`, `idofU`, coefficient table): `macMahonSeries`, `macMahonCoeff`, `coeff_macMahonSeries_neg_two_one`, `macMahonC`, `macMahonSeries_eq_bSeries_mul_cSeries`, `macMahonBSeries_{one,neg_one,two,neg_two,zero}`, `macMahonC_{one,neg_one,two,neg_two,zero}`.
- **Section 2** (`overarching2`, `overarching3`, AAT/AOS/AAT2 cited results): `macMahonSeries_zmod_two_*`, `macMahonCoeff_*_modEq_*`, `macMahonSeries_zmod_three_*`, `macMahonCoeff_neg_two_two_five_mul_add_two`, `macMahonCoeff_neg_two_three_seven_mul_add_{three,five}`, `macMahonCoeff_neg_two_ten_eleven_mul_add_seven`, `macMahonCoeff_neg_two_{three_mul_add_two_three_mul_add_one,three_mul_add_two_three_mul_add_two,eleven_mul_add_ten_eleven_mul_add_seven,seventeen_mul_add_sixteen_seventeen_mul_add_fifteen}`, `macMahonCoeff_one_three_mul_add_two`, `macMahonCoeff_one_three_three_mul_add_one`.
- **Section 3** (`MO3n+1v2`, `MO3n+1v3`, `MO5n+2`): `macMahonCoeff_one_eq_sum`, `macMahonCoeff_one_three_mul_add_three_three_mul_add_one`, `macMahonCoeff_one_three_mul_add_two_three_mul_add_one`, `macMahonCoeff_one_three_mul_add_two_three_mul_add_one_mod_nine`, `macMahonCoeff_one_five_mul_add_four_five_mul_add_two`, `macMahonCoeff_one_seven_mul_add_six_seven_mul_add_one`, `macMahonCoeff_one_eleven_mul_add_ten_eleven_mul_add_seven`.
- **Section 4** (`MOm1`, `MOm14`, `MOm1m5`, `MOneg1mod3`): `macMahonCoeff_neg_one_eq_sum`, `macMahonCoeff_neg_one_three_mul_add_two` (generalizing `1 ≤ t`), `macMahonCoeff_neg_one_pow_two_sub_two_three_mul_add_two`, `macMahonCoeff_neg_one_three_fifteen_mul_add_thirteen`, `macMahonCoeff_neg_one_nine_mul_add_four_twenty_seven_mul_add_nine`, `macMahonCoeff_neg_one_nine_mul_add_seven_twenty_seven_mul`.
- **Section 5** (`MO2`, `MO25`, `MO2_250`, `MO2_375`): `macMahonCoeff_two_eq_sum` (repaired signed `\eqref{idp2}`), `podCount_{twenty_seven_mul_add_twenty_six_mod_three,six_twenty_five_mul_add_one_seven_two_mod_five,six_twenty_five_mul_add_two_nine_seven_mod_five}`, `macMahonCoeff_two_nine_mul_add_four_twenty_seven_mul_add_nine`, `macMahonCoeff_two_nine_mul_add_seven_twenty_seven_mul`, `macMahonCoeff_two_twenty_five_mul_add_twelve_six_twenty_five_mul_add_{two_fifty,three_seven_five}`.
- **Section 6** (`p311`, `p35`, `p37`, `MOm211`, Remark, `MOm225`, `3n+1mod3`, `mod9`): `Combinatorics.weightedPartitionCount_const_three_*` (`LevelOneCongruence`, `PentagonalDissection`, `ColoredPartitionCongruence`), `macMahonCoeff_neg_two_eq_sum`, `macMahonCoeff_neg_two_eleven_mul_add_four_eleven_mul_add_six`, `macMahonCoeff_neg_two_eleven_mul_add_ten_eleven_mul_add_seven`, `macMahonCoeff_neg_two_twenty_five_mul_add_{eleven_twenty_five_mul_add_thirteen,twenty_four_twenty_five_mul_add_twenty_two}`, `macMahonCoeff_neg_two_forty_nine_mul_add_{twenty_three,forty_eight}_mod_seven`, `macMahonCoeff_neg_two_three_mul_three_mul_add_two`, `macMahonCoeff_neg_two_three_mul_add_two_three_mul_add_two_mod_nine`.
- **Section 7** (`MO0`): `macMahonCoeff_zero_eq_sum`, `macMahonCoeff_zero_twenty_seven_mul_add_twenty_six`.
- **Section 8 (Appendix)**: `almostRegularOverpartitionCount_three_fifteen_mul_add_seven_mod_five`.
