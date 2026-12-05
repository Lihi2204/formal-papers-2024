# Revisiting Dice Relabeling using Cyclotomic Polynomials (`arXiv:2408.10331v2`)

## Source & Attribution

- **Title**: *Revisiting Dice Relabeling using Cyclotomic Polynomials*
- **Author(s)**: Yikai Chao, Josh Gabel, Carlye Larson, George David Nasr
- **Copyright**: Copyright © 2024 Yikai Chao, Josh Gabel, Carlye Larson, George David Nasr (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.10331 (`arXiv:2408.10331v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of Yikai Chao, Josh Gabel, Carlye Larson, and George David Nasr, *Revisiting Dice Relabeling using Cyclotomic Polynomials* (`arXiv:2408.10331v2`), covering Sections 1–8 and Appendix A (including the `v2` additions: Examples 4.7, 5.8, and 6.4, and Section 7 Remark 7.2 replacing `v1` Conjecture 7.2).

Every compiled definition, lemma, proposition, theorem, corollary, example, and table entry is formalized inside `namespace Papers.arxiv_2408_10331` and exported from [`Papers/arxiv_2408_10331.lean`](Papers/arxiv_2408_10331/).

## Formalization Notes

All statements below are Case-1 discrepancies where the compiled `arXiv:2408.10331v2` source (`Revisiting_Dice_Cyclotomic.tex`) omits a hypothesis or contains a printing discrepancy while the downstream mathematics remains valid under the sharp repair:

* **Lemma 3.12** (Section 3, `Revisiting_Dice_Cyclotomic.tex:245–247`, `arXiv:2408.10331v2`): states $\prod_{i=0}^k \Phi_{p^i q}(x) = \Phi_q(x^{p^k})$ for primes $p, q$ without requiring $p \neq q$. When $p = q = 2$ and $k = 1$, the left-hand side is $(x + 1)(x^2 + 1)$ whereas the right-hand side is $x^2 + 1$ (`counterexample_prod_cyclotomic_prime_pow_mul_same_prime`, `not_prod_cyclotomic_prime_pow_mul_literal`). Adding `p ≠ q` gives the sharp identity (`prod_cyclotomic_prime_pow_mul`) used in Sections 4–5.
* **Equation (3.8)** (Section 3, `Revisiting_Dice_Cyclotomic.tex:235`, `arXiv:2408.10331v2`, immediately following Equation (3.7)): states $\Phi_{p^k q}(x) = ((x^{p^{k-1}} - 1)(x^{p^k q} - 1)) / ((x^{p^k} - 1)(x^{p^{k-1} q} - 1))$ under the standing assumption that $p, q$ are primes, without requiring $p \neq q$ and $1 \le k$. At $p = q = 2, k = 1$, the cleared-denominator identity fails (`counterexample_cyclotomic_prime_pow_mul_denom_same_prime`). Adding `p ≠ q` and `1 ≤ k` yields `cyclotomic_prime_pow_mul_prime_denom`.
* **Corollary 5.2** (Section 5, `Revisiting_Dice_Cyclotomic.tex:732–734`, `arXiv:2408.10331v2`): states that subtracting multiples of `(1, 1, 0, 1)`, `(1, 0, 1, 1)`, and `(0, 1, 1, 1)` down to a vector with at most one `1` guarantees nonnegative polynomial coefficients. This literal criterion fails at `(p, q, r) = (2, 3, 5)` on `(1, 1, 0, 2)` and across all distinct primes on `(0, 2, 2, 2)` (`counterexample_cor53_1102`, `counterexample_cor53_0222`, `not_cor52_literal`). Subtracting each of the three triples at most once with zero residual `Φ_{pqr}` yields the sharp criterion `isNonnegPoly_pqrCore_of_repaired_reduction`, and all 25 solution dice / 13 pairs in Theorem 5.7 hold unconditionally.
* **Example 5.8** (`m = 30`, Section 5, Table 8, `Revisiting_Dice_Cyclotomic.tex:1048–1095`, `arXiv:2408.10331v2`): in Row 4, the third bullet prints the swapped pair of the first bullet (`ex30Pair12_eq_ex30Pair10`), omitting the `(2, 0, 1, 1) ↔ (0, 2, 1, 1)` nonstandard pair (`ex30MissingPair`). Replacing the duplicate bullet with `ex30MissingPair` and adjoining `s(standardDie 30, standardDie 30)` yields all 13 unordered pairs (`set_twoDicePairs_30`).
* **Remark 6.3** (`Revisiting_Dice_Cyclotomic.tex:1154–1156`, `arXiv:2408.10331v2`): refers to a `(4, 9)` pair matching two standard `6`-sided dice, but prints the `4`-sided die `{1, 1, 4, 4}` (`remarkPrintedFourDie`) paired with an `18`-sided die `{1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 8}` (`remarkPrintedEighteenDie`), whose generating-polynomial product is `2 * (standardDie 6).genPoly ^ 2`. The true `(4, 9)` pair matching two standard `6`-sided dice is `{1, 2, 4, 5}` (`remarkFourDie`, `X Φ_2^2 Φ_6`) paired with `{1, 2, 3, 3, 4, 5, 5, 6, 7}` (`remarkNineDie`, `X Φ_3^2 Φ_6`); both pairs are verified in `remark_four_nine_example`.

Minor proof and display typos that do not affect theorem statements (Section 4 line 385 `Φ_{p^2}(X^2)` for `Φ_{p^2}(X^q)`, Lemma 4.3 case bound, Lemmas 5.3–5.6 proof expansions/bounds, and Corollary 8.5 inner sum limit $\sum_{j=0}^i$ for $\sum_{j=0}^{k-i}$) are documented in the respective module headers and handled directly in the Lean proofs.

## Module Map

* [`Papers/arxiv_2408_10331.lean`](Papers/arxiv_2408_10331/): root export module re-exporting all 13 submodules.
* [`Defs.lean`](Papers/arxiv_2408_10331/Defs.lean): Section 2–3 core definitions (`Die`, `standardDie`, `pairSums`, `SamePairSumFreq`, `IsNonnegPoly`, `IsDiePoly`, `dieOfPoly`, `freqPoly`) and generating-polynomial equivalences.
* [`CyclotomicIdentities.lean`](Papers/arxiv_2408_10331/CyclotomicIdentities.lean): Section 3 cyclotomic identities (`Eq. (3.2)–(3.9)`), `eval_one` formulas, sharp `Lemma 3.12` & `Eq. (3.8)` with `p ≠ q` counterexamples, and `Lemma 3.14` (`prod_cyclotomic_prime_pow_mul`, `cyclotomic_mul_three_primes`).
* [`Solutions.lean`](Papers/arxiv_2408_10331/Solutions.lean): Section 1–2 relabeling predicates (`IsRelabeling`, `IsSolutionDieFor`, `IsSolutionDie`, `IsTwoDicePair`, `IsHeteroTwoDicePair`), Sicherman dice (`isTwoDicePair_sicherman`), UFD cyclotomic factorization (`genPoly_mul_eq_cyclotomic_factorization`), and uniqueness for prime-sided dice.
* [`PowerSeriesUnits.lean`](Papers/arxiv_2408_10331/PowerSeriesUnits.lean): `ℤ⟦X⟧` unit representations (`oneSubXPowUnit`, `coeff_val_inv_oneSubXPowUnit`, `one_sub_X_pow_mul_val_inv_oneSubXPowUnit`), Möbius-function cyclotomic expansions, and `[X¹]` negative-coefficient criteria.
* [`PrimeSqMulPrimeElimination.lean`](Papers/arxiv_2408_10331/PrimeSqMulPrimeElimination.lean): Section 4 `Corollary 4.2`, `Appendix A.1` power-series expansions, and `Lemmas 4.3–4.5` eliminating `(1, 1, 0, 2)`, `(2, 0, 2, 2)`, and `(2, 0, 1, 2)`.
* [`PrimeSqMulPrime.lean`](Papers/arxiv_2408_10331/PrimeSqMulPrime.lean): Section 4 `Tables 1–4` and `Theorem 4.6` (`15` solution dice, `8` unordered pairs of size `p^2 q`, `ncard_solutionDice_p2q`, `ncard_twoDicePairs_p2q`).
* [`ThreePrimesElimination.lean`](Papers/arxiv_2408_10331/ThreePrimesElimination.lean): Section 5 `Corollary 5.1`, `Appendix A.2` expansions, and `Lemmas 5.3–5.6` eliminating `(0, 2, 2, 2)`, `(0, 1, 2, 2)`, `(2, 0, 0, 1)`, and `(1, 1, 1, 2)`.
* [`ThreeDistinctPrimesReduction.lean`](Papers/arxiv_2408_10331/ThreeDistinctPrimesReduction.lean): Section 5 three-prime divisor parametrization (`genPoly_mul_eq_pqrPoly`), `Corollary 5.2` counterexamples & universal negation (`not_cor52_literal`), and sharp repaired reduction (`isNonnegPoly_pqrCore_of_repaired_reduction`).
* [`ThreeDistinctPrimes.lean`](Papers/arxiv_2408_10331/ThreeDistinctPrimes.lean): Section 5 `Tables 5–8` and `Theorem 5.7` (`25` solution dice, `13` pairs of size `p q r`, `ncard_solutionDice_pqr`, `ncard_twoDicePairs_pqr`, `nonvacuity_pqr_2_3_5`).
* [`DifferentSizes.lean`](Papers/arxiv_2408_10331/DifferentSizes.lean): Section 6 `Theorem 6.1`, `Corollary 6.2` (`carlyeDie`, `samePairSumFreq_carlyeDie`, `eq_carlyeDie_of_counts`), and `Figures 1–3` / `Proposition 6.5` / `Corollary 6.6` triangular decompositions.
* [`HeteroRelabeling.lean`](Papers/arxiv_2408_10331/HeteroRelabeling.lean): Section 7 `Proposition 7.1` (`heteroTwoDicePair_primes_iff`), `Remark 7.2` (`v2` replacing `v1` Conjecture 7.2) with the `(6, 5)` counterexample (`isHeteroTwoDicePair_six_five_counterexample`, `not_heteroCoprimeUniqueConjecture`), and `Lemma 7.3` (`k` pairs of sizes `(p, p^k)`, `ncard_heteroTwoDicePair_prime_prime_pow`).
* [`PrimePowerSize.lean`](Papers/arxiv_2408_10331/PrimePowerSize.lean): Section 8 `Theorem 8.1`, `Question 8.2`, `Proposition 8.3`, `Table 9`, `Proposition 8.4`, `Corollary 8.5`, and `Remark 8.6` (central trinomial coefficients `Nat.centralTrinomial k` and weak compositions).
* [`Examples.lean`](Papers/arxiv_2408_10331/Examples.lean): explicit face-list verifications for `Example 4.7` (`m = 12`, `set_twoDicePairs_12`), `Example 5.8` (`m = 30`, `set_twoDicePairs_30`), `Example 6.4` (`(a, b) = (3, 2)`, `differentSize_3_12_example`), and `Remark 6.3` (`remark_four_nine_example`).
