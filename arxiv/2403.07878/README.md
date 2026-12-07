# Three New Classes of Binomial Fibonacci Sums (`arXiv:2403.07878v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Three new classes of binomial Fibonacci sums*
- **Author(s)**: Robert Frontczak
- **Copyright**: Copyright © 2023 Robert Frontczak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.07878 (`arXiv:2403.07878v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical statements, auxiliary lemmas, remarks, and specializations in `arXiv:2403.07878v1`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2403_07878`:

- **Canonical carriers**:
  - Bilateral integer Fibonacci numbers `Int.fib : ℤ → ℤ` (`Mathlib.Data.Int.Fib.Basic`)
  - Bilateral integer Lucas numbers `Int.lucas : ℤ → ℤ` (`PaperLib.Data.Int.Lucas`)
  - Golden ratio and conjugate `Real.goldenRatio`, `Real.goldenConj : ℝ` (`Mathlib.NumberTheory.Real.GoldenRatio`)
  - Binomial coefficients `Nat.choose : ℕ → ℕ → ℕ` (`Mathlib.Data.Nat.Choose.Basic`)

## Formalization Notes

- **Non-zero denominator convention (Section 4, Theorem 16)**: In `sum_relation_fib` and `sum_relation_lucas`, the source statement specifies `(r non-zero)` while dividing by $F_{r+s}$ in $F_{r+s}^{-n}$, $(F_r / F_{r+s})^k$, and $(F_s / F_{r+s})^n$. The formalization states the implicit non-zero denominator requirement $F_{r+s} \neq 0$ (equivalently `hrs : r + s ≠ 0`) explicitly alongside `(hr : r ≠ 0)`.

## Module & Source Correspondence

| Module | Source Section / Results (`arXiv:2403.07878v1`) | Main Lean Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2403_07878/BinetAndDattoli.lean`](Papers/arxiv_2403_07878/BinetAndDattoli.lean) | Sec. 1: Binet forms, Eqs. (1)–(3) (Dattoli identities), Lemma 1 (Eq. (4)), Lemma 2 (Eqs. (5)–(8), Hoggatt–Bicknell shift identities); Sec. 4: Eq. (39) (Dattoli sum relation) | `coe_intLucas_eq`, `neg_one_zpow_add_goldenRatio_zpow_two_mul`, `neg_one_zpow_add_goldenConj_zpow_two_mul`, `intLucas_add_sub_mul_goldenRatio_zpow`, `intLucas_add_sub_mul_goldenConj_zpow`, `intFib_add_sub_mul_goldenRatio_zpow`, `intFib_add_sub_mul_goldenConj_zpow`, `dattoli_identity_one`, `dattoli_identity_two`, `dattoli_identity_three`, `dattoli_sum_relation` (plus `*_homog`) |
| [`Papers/arxiv_2403_07878/FirstClassSums.lean`](Papers/arxiv_2403_07878/FirstClassSums.lean) | Sec. 2: Theorem 1, Corollaries 2–9, Theorem 10, Remark (`s = 2`), Theorem 11 | `first_class_fib_sum`, `first_class_lucas_sum`, `first_class_fib_sum_one_one` … `first_class_lucas_sum_two_neg_four`, `first_class_even_fib_sum`, `first_class_even_lucas_sum`, `first_class_even_fib_sum_two`, `first_class_even_lucas_sum_two`, `first_class_dual_fib_sum`, `first_class_dual_lucas_sum` |
| [`Papers/arxiv_2403_07878/SecondThirdClassSums.lean`](Papers/arxiv_2403_07878/SecondThirdClassSums.lean) | Sec. 3: Theorem 12, Theorem 13, Theorem 14, Theorem 15 | `second_class_fib_sum`, `second_class_lucas_sum`, `second_class_even_fib_sum`, `second_class_even_lucas_sum`, `third_class_fib_sum`, `third_class_lucas_sum`, `third_class_even_fib_sum`, `third_class_even_lucas_sum` |
| [`Papers/arxiv_2403_07878/SumRelations.lean`](Papers/arxiv_2403_07878/SumRelations.lean) | Sec. 1 (Problem H-882), Sec. 4 unnumbered identities, Theorem 16, Theorem 17 | `sum_choose_div_succ_fib_add_lucas`, `sum_choose_div_succ_mul_fib_add_lucas`, `sum_choose_neg_one_pow_div_add_two_fib`, `sum_choose_neg_one_pow_div_add_two_lucas`, `sum_choose_neg_one_pow_div_add_two_fib_add_lucas`, `sum_relation_fib`, `sum_relation_lucas`, `sum_relation_particular_fib`, `sum_relation_particular_lucas`, `sum_relation_even_fib`, `sum_relation_even_lucas`, `sum_relation_even_particular_fib`, `sum_relation_even_particular_lucas` |
| [`Papers/arxiv_2403_07878.lean`](Papers/arxiv_2403_07878/) | Root export module | Re-exports all four modules above |
