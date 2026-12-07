# Exploring Functional Identities: From Division Rings to Matrix Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the paper *"Exploring Functional Identities: From Division Rings to Matrix Algebras"* (`arXiv:2403.17970v1`) by Daniel Kawai and Bruno Leonardo Macedo Ferreira.

## Formalization Notes

All main theorems, examples, and proofs in Section 2 of `arXiv:2403.17970v1` hold as stated. One minor background statement discrepancy in the introductory literature review is recorded below.

### 1. Noncommutativity Hypothesis in the Introductory Summary of Vukman's Theorem

- **Source location**: `arXiv:2403.17970v1`, Section 1 (Introduction), Eq. (1).
- **Note**: Summarizing J. Vukman, *"A note on additive mappings in noncommutative fields"*, Bull. Austral. Math. Soc. 36 (1987), 499–502, the introduction writes that if $D$ is a division ring with characteristic different from $2$ and $f : D \to D$ is an additive function satisfying $f(x) = -x^2 f(x^{-1})$ for all $x \neq 0$, then $f(x) = 0$ for all $x \in D$. In Vukman (1987), $D$ is assumed to be a *noncommutative* division ring ("noncommutative field"). Over a commutative field $K(X)$ of characteristic different from $2$, any nonzero derivation $d : K(X) \to K(X)$ (such as formal differentiation $\frac{d}{dX}$ on $\mathbb{Q}(X)$) is additive and satisfies $d(x^{-1}) = -x^{-2} d(x)$, i.e., $d(x) = -x^2 d(x^{-1})$ for all $x \neq 0$, while $d(X) = 1 \neq 0$.
- **Counterexample in Lean**: `Papers.arxiv_2403_17970.DivisionRing.exists_commutative_ne_zero_eq_neg_sq_mul_inv` in `Papers/arxiv-2403.17970/OddDegreeMatrix.lean` exhibits formal differentiation on the commutative division ring `RatFunc ℚ` ($\mathbb{Q}(X)$, which has characteristic $0 \neq 2$) satisfying $f(x) = -x^2 f(x^{-1})$ for all $x \neq 0$ and $f(X) \neq 0$.
- **Amended statement in Lean**: `Papers.arxiv_2403_17970.DivisionRing.eq_zero_of_eq_neg_sq_mul_inv` in `Papers/arxiv-2403.17970/OddDegreeMatrix.lean` includes Vukman's hypothesis `¬ IsMulCommutative D` and proves $f = 0$ over every noncommutative division ring $D$ with `ringChar D ≠ 2`. (None of the paper's main results in Section 2 depend on this introductory summary.)

## Source & Attribution

- **Title**: Exploring Functional Identities: From Division Rings to Matrix Algebras
- **Authors**: Daniel Kawai and Bruno Leonardo Macedo Ferreira
- **Copyright**: Copyright © 2024 Daniel Kawai and Bruno Leonardo Macedo Ferreira (retained under the Creative Commons license below)
- **Source**: <https://arxiv.org/abs/2403.17970v1> (formalized from `arXiv:2403.17970v1`, March 16, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical summary <https://creativecommons.org/licenses/by/4.0/> and full legal code <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: The original work is provided "as-is" and without warranties of any kind, as set forth in Section 5 of `CC BY 4.0` (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2403.17970.lean` and `Papers/arxiv-2403.17970/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint `arXiv:2403.17970v1`, translating its mathematical definitions, statements, and proofs into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

Every theorem, example, remark, and intermediate identity in the compiled source `arXiv:2403.17970v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms:

- **Odd-degree matrix algebras over division rings**: Over an arbitrary division ring $D$ (without commutativity assumptions) of characteristic different from $2$, if $n \in \mathbb{Z}$ is odd and $f, g : M_m(D) \to+ M_m(D)$ satisfy $x^{-n} f(x) + g(x^{-1}) = 0$ for every invertible matrix $x \in M_m(D)^\times$, then $f = 0$ and $g = 0$ (`Papers.arxiv_2403_17970.Matrix.eq_zero_of_odd_zpow_add_inv`), recovering the $n = 1$ theorem of Ferreira, Dantas, and Moraes (`Papers.arxiv_2403_17970.Matrix.eq_zero_of_inv_mul_add_inv`).
- **Even-degree division rings and characteristic sharpness**: Over any division ring $D$ with $\mathrm{ringChar}\,D = 0$ or $n < \mathrm{ringChar}\,D$ for an even integer $n > 2$, additive maps $f, g : D \to+ D$ satisfying $x^{-n} f(x) + g(x^{-1}) = 0$ for all $x \neq 0$ satisfy $f = 0$ and $g = 0$ (`Papers.arxiv_2403_17970.DivisionRing.eq_zero_of_even_inv_pow_mul_add_inv`, `Papers.arxiv_2403_17970.DivisionRing.eq_zero_of_even_zpow_mul_add_inv`). On $\mathbb{Z}/p\mathbb{Z}$ whenever $(p - 1) \mid (n - 2)$, the nonzero additive maps $f(x) = x$ and $g(x) = -x$ satisfy the same identity (`Papers.arxiv_2403_17970.DivisionRing.zmod_exists_ne_zero_zpow_mul_add_inv`), establishing sharpness of the characteristic hypotheses at $p = 2$, $n = 4$, and $n = 6$.
- **Characteristic-two rational function field $\mathbb{Z}_2(t)$**: On the rational function field $D = \mathbb{Z}_2(t)$ (`RatFunc (ZMod 2)`), for every pair $(A, B) \in D^2$ there exists a unique pair $(f, g)$ of additive maps $D \to+ D$ with $f(1) = A$, $f(t) = B$, and $x^{-1} f(x) + g(x^{-1}) = 0$ for all $x \neq 0$ (`Papers.arxiv_2403_17970.RatFunc.existsUnique_inv_mul_add_inv_zmod2`), given explicitly in terms of the unique Frobenius decomposition $x = u^2 + v^2 t$ by $f(x) = g(x) = u A + v B$ (`Papers.arxiv_2403_17970.RatFunc.charTwoInvAddHom`). Together with `Papers.arxiv_2403_17970.RatFunc.not_perfectField_zmod2`, this resolves Question 1.2 of Ferreira, Dantas, and Moraes (2023) in the negative (`Papers.arxiv_2403_17970.RatFunc.exists_charTwo_not_perfectField_inv_mul_add_inv`).

## Section-to-Module Mapping

| Source section (`arXiv:2403.17970v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1, Eq. (1) | `Papers/arxiv-2403.17970/OddDegreeMatrix.lean` | `Papers.arxiv_2403_17970.DivisionRing.eq_zero_of_eq_neg_sq_mul_inv`, `Papers.arxiv_2403_17970.DivisionRing.exists_commutative_ne_zero_eq_neg_sq_mul_inv` |
| Section 1, Theorem 1.1 | `Papers/arxiv-2403.17970/OddDegreeMatrix.lean` | `Papers.arxiv_2403_17970.Matrix.eq_zero_of_inv_mul_add_inv` |
| Section 2, Theorem 2.1 | `Papers/arxiv-2403.17970/OddDegreeMatrix.lean` | `Papers.arxiv_2403_17970.Matrix.eq_zero_of_odd_zpow_add_inv_fintype`, `Papers.arxiv_2403_17970.Matrix.eq_zero_of_odd_zpow_add_inv`, `Papers.arxiv_2403_17970.Matrix.quaternion_matrix_two_odd_zpow_eq_zero` |
| Section 2, Hua's identity, Theorem 2.2, Example 2.1, Remark 2.1 | `Papers/arxiv-2403.17970/EvenDegreeDivisionRing.lean` | `Papers.arxiv_2403_17970.DivisionRing.sub_inv_add_inv_sub_eq_mul_self`, `Papers.arxiv_2403_17970.DivisionRing.eq_zero_of_even_inv_pow_mul_add_inv`, `Papers.arxiv_2403_17970.DivisionRing.eq_zero_of_even_zpow_mul_add_inv`, `Papers.arxiv_2403_17970.DivisionRing.zmod_exists_ne_zero_zpow_mul_add_inv`, `Papers.arxiv_2403_17970.DivisionRing.zmod_exists_ne_zero_four_of_prime_le_four`, `Papers.arxiv_2403_17970.DivisionRing.zmod_exists_ne_zero_six_of_prime_le_six` |
| Section 1, Question 1.2 | `Papers/arxiv-2403.17970/CharTwoRatFunc.lean` | `Papers.arxiv_2403_17970.RatFunc.not_perfectField_zmod2`, `Papers.arxiv_2403_17970.RatFunc.exists_charTwo_not_perfectField_inv_mul_add_inv` |
| Section 2, Theorem 2.3 | `Papers/arxiv-2403.17970/CharTwoRatFunc.lean` | `Papers.arxiv_2403_17970.DivisionRing.apply_mul_self_eq_mul_of_charP_two`, `Papers.arxiv_2403_17970.DivisionRing.eq_of_inv_mul_add_inv_of_charP_two`, `Papers.arxiv_2403_17970.RatFunc.existsUnique_sq_add_sq_mul_X`, `Papers.arxiv_2403_17970.RatFunc.charTwoInvAddHom`, `Papers.arxiv_2403_17970.RatFunc.existsUnique_inv_mul_add_inv_zmod2` |
| Umbrella re-export | `Papers/arxiv-2403.17970.lean` | Re-exports all three modules above |
