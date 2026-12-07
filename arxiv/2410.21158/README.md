# On a Weak Form of Ennola's Conjecture About Certain Cubic Number Fields (`arXiv:2410.21158`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file logs mathematical discrepancies discovered during the formalization of Jinwoo Choi and
Dohyeong Kim, *On a weak form of Ennola's conjecture about certain cubic number fields*
(`arXiv:2410.21158`, *Research in Number Theory*, 2025, DOI `10.1007/s40993-025-00627-9`),
referencing `ennola_conjecture.tex`.

### 1. Sign of the middle term in $R_{a,b}(T)$ (Conjecture 1, `ennola_conjecture.tex:117`)

- **Source location**: Section 2, Conjecture 1 (`\label{conj1}`,
  `ennola_conjecture.tex:117` and eq. `\eqref{eq:3}`, lines 120–125).
- **Statement in source**: For even $a$ and odd $b$, Conjecture 1 prints
  $$R_{a,b}(T) = \frac{1}{T^{a}} - \frac{(-1)^{a+b}}{T^{b}} + T^{a+b}$$
  and asserts in `\eqref{eq:3}` that for $d \in \{a, b, a + b\}$,
  $P_{|d|}(-R_{a,b}(T), -R_{a,b}(1/T))$ equals $-S_{a,b}(1/T^{|d|})$ if $d = a$ and
  $R_{a,b}(1/T^{|d|})$ if $d \in \{b, a + b\}$.
- **Discrepancy and counterexample**: When $a$ is even and $b$ is odd, $(-1)^{a+b} = -1$, so the
  printed formula gives $R_{a,b}^{\mathrm{orig}}(T) = T^{-a} + T^{-b} + T^{a+b} = S_{a,b}(T)$,
  for which `\eqref{eq:3}` fails already at $a = 2$, $b = 1$, $d = 2$: the coefficient of $T^3$ in
  $P_2(-R_{2,1}^{\mathrm{orig}}(T), -R_{2,1}^{\mathrm{orig}}(1/T))$ is $-4$, whereas the
  coefficient of $T^3$ in $-S_{2,1}(1/T^2)$ is $0$.
  - Formalized counterexample (under standard Lean axioms):
    `Papers.arxiv_2410_21158.Ennola.not_aeval_louboutinPoly_laurentROrig` (using the literal
    source formula `Papers.arxiv_2410_21158.Ennola.laurentROrig`).
- **Formalization**: Changing the minus sign before $(-1)^{a+b} T^{-b}$ to a plus sign gives
  $$R_{a,b}(T) = \frac{1}{T^{a}} + \frac{(-1)^{a+b}}{T^{b}} + T^{a+b}$$
  (`Papers.arxiv_2410_21158.Ennola.laurentR`), which matches the definition used in the proof of
  Conjecture 1 (`ennola_conjecture.tex:357`, where $x_1 = -T^{-a}$, $x_2 = T^{-b}$,
  $x_3 = -T^{a+b}$ sum to $-R_{a,b}(T)$), Proposition 1 (`ennola_conjecture.tex:134`), and
  Section 4 (`ennola_conjecture.tex:480`–`685`). With this repair, `\eqref{eq:3}` holds unconditionally
  (`Papers.arxiv_2410_21158.Ennola.aeval_louboutinPoly_laurentR` and
  `Papers.arxiv_2410_21158.Ennola.aeval_louboutinPolyRat_laurentR`), and all downstream results
  follow without modification.

## Source & Attribution

- **Title**: *On a weak form of Ennola's conjecture about certain cubic number fields*
- **Author(s)**: Jinwoo Choi, Dohyeong Kim
- **Copyright**: Copyright © 2024–2025 Jinwoo Choi, Dohyeong Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.21158 (`arXiv:2410.21158v3`); DOI: https://doi.org/10.1007/s40993-025-00627-9; *Research in Number Theory* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Jinwoo Choi and Dohyeong
Kim, *On a weak form of Ennola's conjecture about certain cubic number fields* (`arXiv:2410.21158`).
Every definition, example, lemma, proposition, conjecture, corollary, and main theorem in
`ennola_conjecture.tex` — including Louboutin's Proposition 1
(Proposition 19 of Louboutin 2021), Conjecture 1 (Conjecture 14 of Louboutin 2021), Conjecture 2
(Conjecture 20 of Louboutin 2021) across both positive and negative indices, the three special
lines of Eisenstein norm $3$, the even-prime obstruction $2 \nmid j_l$, Gauss reduction on
index-$p$ sublattices, and Theorem 1 (weak form of Ennola's conjecture) — is proved from first
principles strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with no external axiom pillars or conjecture hypotheses.

All declarations live in `namespace Papers.arxiv_2410_21158.Ennola` and are built directly on
canonical Mathlib and PaperLib carriers (`AdjoinRoot`, `NumberField`,
`NumberField.RingOfIntegers`, `NumberField.Units`, `NumberField.IsTotallyReal`,
`Ring.IsExceptionalUnit`, `MvPolynomial`, and `LaurentPolynomial`).

One minor sign typo in the printed definition of $R_{a,b}(T)$ in Conjecture 1
(`ennola_conjecture.tex:117`) was identified, refuted on the literal formula, and repaired to match
the rest of the paper; see `## Formalization Notes`. In Conjecture 2 (`ennola_conjecture.tex:160`),
the third excluded family `(-b/2, b)` before "with $b \geq 2$ even" is written explicitly as
`b ≠ -2 * a` in `Ennola.conj2`.

## Module Map

All modules are re-exported by [`Papers/arxiv_2410_21158.lean`](Papers/arxiv_2410_21158/):

| Module | Role |
|---|---|
| [`EnnolaField.lean`](Papers/arxiv_2410_21158/EnnolaField.lean) | Section 1 setup: $f_l(X) = X^3 + (l - 1)X^2 - lX - 1$, irreducibility over $\mathbb{Q}$, canonical field $\mathbb{Q}(\epsilon_l)$, exceptionality of $\epsilon_l$, total reality and $O(l^{-3})$ root asymptotics, Dirichlet unit rank $2$, non-Galois property, and the unit subgroup $\langle -1, \epsilon_l, \epsilon_l - 1 \rangle$ with unit index $j_l$. |
| [`NewtonPolynomials.lean`](Papers/arxiv_2410_21158/NewtonPolynomials.lean) | Section 2–3: Definition 1 ($P_d$), Example 1, Theorem 2 (Newton identities for three variables), Example 2, Proposition 2 (integrality and explicit formula for $P_d$), Corollary 1, and Conjecture 1 (including the counterexample for literal $R_{a,b}$ and the amended identity). |
| [`PowerAsymptotics.lean`](Papers/arxiv_2410_21158/PowerAsymptotics.lean) | Real power/root asymptotics, trace approximation of $m$-th roots of $\epsilon_{a,b}$, weighted-degree perturbation estimates, and non-$m$-th-power obstructions for $\epsilon_l$, $\epsilon_l - 1$, and $\epsilon_l / (\epsilon_l - 1)$. |
| [`PropositionOne.lean`](Papers/arxiv_2410_21158/PropositionOne.lean) | Louboutin's Proposition 1 (Proposition 19 of Louboutin 2021): $R_{a,b,m}(T)$, Table 1 ($F_{a,b}$), Table 2 ($M_{a,b}$), weighted-degree bounds, and the general non-$m$-th-power criterion for $\epsilon_{a,b}$. |
| [`PerturbationDegree.lean`](Papers/arxiv_2410_21158/PerturbationDegree.lean) | Laurent polynomial degree API and first-order perturbation expansions for $P_d(X + \Delta X, Y + \Delta Y)$ used in the Section 4 degree calculations. |
| [`LatticeReduction.lean`](Papers/arxiv_2410_21158/LatticeReduction.lean) | Eisenstein norm $Q(a, b) = a^2 + ab + b^2$, Gauss lattice reduction on $\mathbb{Z}^2$, and existence of short primitive vectors in index-$p$ sublattices. |
| [`ConjectureTwo.lean`](Papers/arxiv_2410_21158/ConjectureTwo.lean) | Section 4: Table 3 ($G_{a,b}$), exact leading coefficient computations in all six subcases (4.1.1–4.3.2), $\deg G_{a,b,m} = -\min(a, b)^2$, and positive-index Conjecture 2 (`Ennola.conj2_pos`). |
| [`NegativeIndices.lean`](Papers/arxiv_2410_21158/NegativeIndices.lean) | Extension of Conjecture 2 and the non-$m$-th-power criterion to negative indices $a < 0$, $b \geq 1$ via the symmetry of $\{a, b, -(a + b)\}$. |
| [`WeakEnnola.lean`](Papers/arxiv_2410_21158/WeakEnnola.lean) | Unified Conjecture 2 (`Ennola.conj2`), special-line non-power obstructions for $(1, 1)$, $(-2, 1)$, $(-1, 2)$, the even-prime bound $2 \nmid j_l$ for $l \geq 300$, and Theorem 1 (`Ennola.weak_ennola_prime`, `Ennola.weak_ennola_factorial`, and universal cubic-field versions). |

## Source-to-Lean Correspondence

| Paper item (`ennola_conjecture.tex`) | Lean declaration (`Papers.arxiv_2410_21158.Ennola.*`) |
|---|---|
| Section 1, eq. `(1)` (lines 43–56): $f_l$, $\mathbb{Q}(\epsilon_l)$, exceptionality, total reality, rank 2, non-Galois, $j_l$ | `ennolaPoly`, `EnnolaField`, `isExceptionalUnit_of_aeval`, `isTotallyReal_of_aeval`, `rank_eq_two_of_aeval`, `not_isGalois_of_aeval`, `unitSubgroup`, `unitIndex`, `ennolaField_three_invariants` |
| Section 1, Theorem 1 (lines 70–74): weak form of Ennola's conjecture | `exists_not_dvd_unitIndex_of_prime`, `weak_ennola_prime`, `weak_ennola_prime_of_aeval`, `weak_ennola_factorial`, `weak_ennola_factorial_of_aeval` |
| Section 2, Definition 1 & Example 1 (lines 92–106): $P_d(X, Y)$ and $d = 1, 2, 3, 4$ | `louboutinPolyRat`, `louboutinPoly`, `louboutinPoly_one`..`louboutinPoly_four` |
| Section 2, Conjecture 1 (lines 110–126): eq. `(2)` and repaired eq. `(3)` (plus literal counterexample) | `laurentS`, `laurentROrig`, `laurentR`, `aeval_louboutinPoly_laurentS`, `not_aeval_louboutinPoly_laurentROrig`, `aeval_louboutinPoly_laurentR`, `aeval_louboutinPolyRat_laurentR` |
| Section 2, Proposition 1 & Tables 1–2 (lines 132–179): Louboutin's non-$m$-th-power criterion | `laurentRm`, `tableOneF`, `tableTwoM`, `tableOneF_weightedDeg`, `prop1` |
| Section 2, Conjecture 2 (lines 159–185): $\deg G_{a,b,m_{a,b}} < 0$ and $B_{a,b,m_{a,b}} \leq m_{a,b}$ | `conj2_pos`, `fullF`, `fullM`, `fullN`, `conj2` |
| Section 3, Theorem 2 & Example 2 (lines 192–221): Newton identities $f_d(\sigma_1, \sigma_2, \sigma_3)$ | `newtonPoly`, `newtonPoly_zero`..`newtonPoly_four`, `psum_three_recurrence`, `psum_three_eq_aeval_newtonPoly` |
| Section 3, Proposition 2 & Corollary 1 (lines 223–347): $P_d \in \mathbb{Z}[X, Y]$ and $P_d(x_1+x_2+x_3, x_1^{-1}+x_2^{-1}+x_3^{-1}) = -(x_1^{-d}+x_2^{-d}+x_3^{-d})$ | `louboutinPolyRat_eq_map_louboutinPoly`, `aeval_louboutinPoly_eq_neg_sum_inv_pow` |
| Section 4, Table 3 & Subcases 4.1.1–4.3.2 (lines 382–685): $G_{a,b}(T)$ and $\deg G_{a,b,m_{a,b}} = -\min(a,b)^2$ | `tableThreeG`, `aeval_tableOneF_laurentR`, `tableOneG`, `tableOneG_coeff_case1_gt`..`tableOneG_coeff_case3_lt`, `tableOneG_degree_eq_neg_min_sq` |
