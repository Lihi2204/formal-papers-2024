# Notes on $2D$ $\mathbb{F}_p$-Selberg Integrals

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander Varchenko, *Notes on $2D$ $\mathbb{F}_p$-Selberg integrals* (`arXiv:2409.08442v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The source preprint (`arXiv:2409.08442v1`) contains three minor sign discrepancies, each verified by an explicit Lean counterexample and a proved sharp statement on canonical `fpSelberg2D`.

1. **Section 3.5, Lemma 3.7(iii), equation (3.22)**:
   Under $\delta = a + b + 2c + 1 - 2p = 0$, $a + b \ge p - 1$, and $a + c \ge p$, equation (3.22) prints a leading minus sign before
   $$\frac{(2c - 1)!}{(c - 1)!} \frac{a!\,(a + c - p)!\,b!\,(b + c)!}{(a + b + c - p + 1)!\,(a + b + 2c - 2p + 1)!}.$$
   From equation (3.23), $\bar S(a, b, c; 1, 2) = (-1)^{b+1} \frac{a!\,b!}{(a + b - p + 1)!}$, and substituting Wilson complements $(a + b + 1 - p)!\,(2c - 1)! = (-1)^{a+b+2-p}$, $(a + b + c + 1 - p)!\,(c - 1)! = (-1)^c$, and $(a + c - p)!\,(b + c)! = (-1)^{b+c+1}$ multiplies the sign factor by $(-1)^{b+1 + a+b+2-p - c - (b+c+1)} = (-1)^{a+b+p-2c} = 1$, since $a + b + 2c + 1 = 2p$ and $p$ is odd. Thus the exact sign is $+$, not $-$.
   - Counterexample at $(p, a, b, c) = (3, 2, 1, 1)$: [`erratum_S12_hat_counterexample`](Papers/arxiv_2409_08442/RelationsAndErrata.lean) shows $\bar S(2, 1, 1; 1, 2) = 2 \in \mathbb{F}_3$, whereas the printed minus formula evaluates to $1 \in \mathbb{F}_3$.
   - Amended theorem: [`lem_12_iii_right`](Papers/arxiv_2409_08442/CycleOneTwoBoundary.lean).

2. **Section 3.5, Theorem 3.9(ii), equation (3.25)**:
   Because the proof of part (ii) reduces downward in $b$ to equation (3.22), the same leading minus sign is carried over into equation (3.25) under $\delta > 0$, $2c < p$, $a + c \ge p$, and $b + c < p$. The exact formula carries a $+$ sign.
   - Counterexample at $(p, a, b, c) = (5, 4, 2, 2)$: [`erratum_S121_counterexample`](Papers/arxiv_2409_08442/RelationsAndErrata.lean) shows $\bar S(4, 2, 2; 1, 2) = 3 \in \mathbb{F}_5$, whereas the printed minus formula evaluates to $2 \in \mathbb{F}_5$.
   - Amended theorem: [`thm_2d12_ii`](Papers/arxiv_2409_08442/CyclesOneTwoAndHigher.lean).

3. **Section 3.9, Example 3.14**:
   At $p = 7$ and $(a, b, c) = (6, 6, 3)$ (regime `(R2)`), the example writes $\bar S(6, 6, 3; 2, 2) = 2$ (alongside a dot typo `6.6,3`), omitting the leading minus sign in equation (3.36):
   $$-\frac{6!}{3!} \cdot \frac{6!\,2!\,6!\,2!}{2!\,5!} \equiv -(1) \cdot \frac{(-1) \cdot 2 \cdot (-1) \cdot 2}{2 \cdot 1} = -2 \equiv 5 \pmod{7}.$$
   - Counterexample: [`erratum_ex_3_7_counterexample`](Papers/arxiv_2409_08442/RelationsAndErrata.lean) proves $\bar S(6, 6, 3; 2, 2) = 5 \neq 2 \pmod{7}$.
   - Repaired evaluation: [`ex_3_7_r2`](Papers/arxiv_2409_08442/RelationsAndErrata.lean).

## Source & Attribution

- **Title**: *Notes on $2D$ $\mathbb F_p$-Selberg integrals*
- **Author(s)**: Alexander Varchenko
- **Copyright**: Copyright © 2024 Alexander Varchenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.08442 (`arXiv:2409.08442v1`); arXiv math.AG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every section, lemma, theorem, corollary, numerical example, and alternative proof of `arXiv:2409.08442v1` (with zero external megatheorems and zero open-conjecture hypotheses) is formalized under standard Lean axioms inside `namespace Papers.arxiv_2409_08442` on canonical multivariate polynomial (`MvPolynomial`), univariate polynomial (`Polynomial`), multivariate Laurent polynomial (`MvLaurentPolynomial`), and finite-field (`ZMod p`) carriers. Three minor sign discrepancies in the source preprint are recorded with compiling counterexamples and proved sharp formulas in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Results | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec 1 (Theorem 1.1), Sec 2 (Theorem 2.1, Lemmas 2.2–2.5, Morris identity), Sec 3.1 ($\bar S$), Sec 3.2 (Theorem 3.1, Corollary 3.2) | [PreliminariesAndRecursion.lean](Papers/arxiv_2409_08442/PreliminariesAndRecursion.lean) | `thm_nd`, `thm_L`, `lem_ca`, `lem_ga`, `lem_St`, `bf1`, `bf2`, `thm_Mid`, `thm_Mim`, `selbergMasterPoly2D`, `selbergInt2D`, `fpSelberg2D`, `Ao1`–`Ao4`, `Ar1`, `Ar2`, `fpSelberg2D_step_down_a`, `fpSelberg2D_step_up_a`, `fpSelberg2D_step_down_b`, `fpSelberg2D_step_up_b` |
| Sec 3.3 ($[1, 1]_p$: Lemma 3.3, eq. (3.13), Theorem 3.4) & Sec 3.4 ($[2, 2]_p$: Lemma 3.5, eq. (3.19), Theorem 3.6) | [CyclesOneOneAndTwoTwo.lean](Papers/arxiv_2409_08442/CyclesOneOneAndTwoTwo.lean) | `lem_i11`, `selbergInt2D_one_one_eq_morris`, `selbergInt2D_one_one_mul_factorial`, `thm_2d1`, `lem_i22`, `selbergInt2D_two_two_eq_morris`, `selbergInt2D_two_two_mul_factorial`, `thm_2d2` |
| Sec 3.5 boundary ($\delta \le 0$: degree-edge Beta reduction, $a = p - 1$ congruence, reflection identity, Lemma 3.7, Corollary 3.8) | [CycleOneTwoBoundary.lean](Papers/arxiv_2409_08442/CycleOneTwoBoundary.lean) | `selbergInt2D_edge_eq`, `fpSelberg2D_edge_eq_beta`, `fpSelberg2D_prime_sub_one_two`, `fpSelberg2D_one_two_symm_sub_one`, `lem_12_i`, `lem_12_ii`, `lem_12_iii`, `lem_12_iii_left`, `lem_12_iii_right`, `lem_12`, `cor_lem_12` |
| Sec 3.5 positive-$\delta$ (Theorem 3.9), Sec 3.6 ($[1, 3]_p$, Theorem 3.10), Sec 3.7 ($[2, 3]_p$, Theorem 3.11), Sec 3.8 ($[l_1, l_2]_p$, Theorem 3.12) | [CyclesOneTwoAndHigher.lean](Papers/arxiv_2409_08442/CyclesOneTwoAndHigher.lean) | `thm_2d12_i`–`thm_2d12_vi`, `thm_2d12`, `thm_2d13_i`, `thm_2d13_ii`, `thm_2d13`, `thm_2d23`, `thm_2dl1l2` |
| Sec 1 (Theorem 1.2), Sec 3.9 (Theorem 3.13 & Example 3.14 at $p = 7$), Sec 3.10 (direct $(x_1 - x_2)^p$ skew-symmetry proof of eq. (3.38)), and formalization notes counterexamples | [RelationsAndErrata.lean](Papers/arxiv_2409_08442/RelationsAndErrata.lean) | `RelConditionOne`, `RelConditionTwo`, `RelConditionThree`, `thm_rels`, `thm_intro`, `ex_3_7_r1`, `ex_3_7_r2`, `ex_3_7_r3`, `skewSelbergPoly2D`, `sec48_rel_22_13`, `erratum_S12_hat_counterexample`, `erratum_S121_counterexample`, `erratum_ex_3_7_counterexample` |
| Public root export | [../arxiv_2409_08442.lean](Papers/arxiv_2409_08442/) | Imports and re-exports all five modules |
