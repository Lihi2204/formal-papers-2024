# Formalization of `arXiv:2408.13900v1`: *Undecidability of expansions of Laurent series fields by cyclic discrete subgroups*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Leo Gitin's paper *Undecidability of expansions of Laurent series fields by cyclic discrete subgroups* (`arXiv:2408.13900v1`, Proceedings of the 14th Panhellenic Logic Symposium, 2024, pp. 79–84). Every definition, lemma, proposition, example, remark, and theorem from the compiled paper is formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source paper: Leo Gitin, *Undecidability of expansions of Laurent series fields by cyclic discrete subgroups*, `arXiv:2408.13900v1` (`https://arxiv.org/abs/2408.13900`), Proceedings of the 14th Panhellenic Logic Symposium (PLS 2024), pp. 79–84.

All counterexample and repair theorems referenced below are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Alternating Sign in the Printed Witness of Example 4 (`main.tex:163`, `expl:counter`)

- **Compiled source claim (`main.tex:156–166`, `arXiv:2408.13900v1`)**:
  For $p = q = 3$ in $\mathbb{F}_3(\!(t)\!)$ and $\alpha = (t^{-3} + 1 + t + t^2)^{-1}$ (which has $v_t(\alpha) = 3$), Example 4 asserts that $\alpha^{-2} - \alpha^{-1} = a^3 - a$ has a solution in $\mathbb{F}_3(\!(t)\!)$ and writes at `main.tex:163`:
  $$a = t^{-2} + t^{-1} - t + t^2 + \sum_{i \ge 0} (-1)^i (-t^{4 \cdot 3^i} + t^{6 \cdot 3^i}).$$

- **Note**:
  While the existence claim $\exists a \in \mathbb{F}_3(\!(t)\!),\; \alpha^{-2} - \alpha^{-1} = a^3 - a$ is **true** (so the failure of the $N = 1$ coding equivalence at $(n, m) = (1, 2)$ holds as claimed), the printed explicit formula with $(-1)^i$ does not satisfy $\alpha^{-2} - \alpha^{-1} = a^3 - a$ in $\mathbb{F}_3(\!(t)\!)$.
  Setting
  $$a_{\mathrm{tail}} = \sum_{i \ge 0} (-1)^i (-t^{4 \cdot 3^i} + t^{6 \cdot 3^i}),$$
  the $i = 0$ term is $-t^4 + t^6$ and the $i = 1$ term is $+t^{12} - t^{18}$. Consequently, the $t^{12}$-coefficient of $a_{\mathrm{tail}}^3 - a_{\mathrm{tail}}$ is $(-1)^3 - 1 = -2 = 1 \pmod 3$, whereas both $\alpha^{-2} - \alpha^{-1}$ and $(t^{-2} + t^{-1} - t + t^2)^3 - (t^{-2} + t^{-1} - t + t^2)$ have $t^{12}$-coefficient $0$. Hence $(a^3 - a)$ has $t^{12}$-coefficient $1 \ne 0$.

- **Formal refutation in Lean**:
  - `Papers.arxiv_2408_13900.counterAlpha`: $\alpha = (t^{-3} + 1 + t + t^2)^{-1}$ in `LaurentSeries (ZMod 3)`.
  - `Papers.arxiv_2408_13900.printedWitness`: the printed series with alternating factor `(-1) ^ i`.
  - `Papers.arxiv_2408_13900.printedWitness_ne_artinSchreier`: proves
    `counterAlpha ^ (-2 : ℤ) - counterAlpha ^ (-1 : ℤ) ≠ printedWitness ^ 3 - printedWitness`
    by comparing the coefficient at degree `12` (`0` vs `1` in `ZMod 3`).

- **Adjusted formulation and downstream impact**:
  Removing the alternating factor $(-1)^i$ from the tail gives
  $$a_{\mathrm{rep}} = t^{-2} + t^{-1} - t + t^2 + \sum_{i \ge 0} (-t^{4 \cdot 3^i} + t^{6 \cdot 3^i}),$$
  whose tail satisfies $a_{\mathrm{rep,tail}}^3 - a_{\mathrm{rep,tail}} = t^4 - t^6$ by telescoping, yielding an exact solution to $\alpha^{-2} - \alpha^{-1} = a_{\mathrm{rep}}^3 - a_{\mathrm{rep}}$ (`Papers.arxiv_2408_13900.repairedWitness` and `Papers.arxiv_2408_13900.repairedWitness_artinSchreier`).
  Example 4's mathematical conclusion (`Papers.arxiv_2408_13900.example4_coding_fails`) and all downstream results in the paper hold without modification.

## Source & Attribution

- **Title**: *Undecidability of expansions of Laurent series fields by cyclic discrete subgroups*
- **Author(s)**: Leo Gitin
- **Copyright**: Copyright © 2024 Leo Gitin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.13900 (`arXiv:2408.13900v1`); Proceedings of the 14th Panhellenic Logic Symposium, July 1-5, 2024, Thessaloniki, Greece, pp. 79-84
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Over a finite field $\mathbb{F}_q$ of characteristic $p$, Pheidas (1987) proved that the existential first-order theory $\mathrm{Th}_{\exists}(\mathbb{F}_q(\!(t)\!), t, \{t^n \mid n > 0\})$ (and hence, via Anscombe–Koenigsmann's existential parameter-free definability of $\mathbb{F}_q\llbracket t \rrbracket$, also $\mathrm{Th}_{\exists}(\mathbb{F}_q(\!(t)\!), t, t^{\mathbb{Z}})$) is undecidable by existentially interpreting $(\mathbb{N}, 0, 1, +, \mid_p)$ via Artin–Schreier equations $\alpha^{-m} - \alpha^{-n} = a^p - a$.

Gitin extends Pheidas' theorem from $t$ to **any** element $\alpha \in \mathbb{F}_q(\!(t)\!)$ of positive $t$-adic valuation $v_t(\alpha) > 0$:

1. When $p \nmid v_t(\alpha)$ (or $\alpha = \beta^{p^k}$ with $p \nmid v_t(\beta)$), the original $N = 1$ coding $\alpha^{-m} - \alpha^{-n} = a^p - a$ succeeds (Lemma 2, Remark 3).
2. When $p \mid v_t(\alpha)$ and $\alpha$ is not a $p$-th power, $N = 1$ coding can fail (Example 4 over $\mathbb{F}_3(\!(t)\!)$). Using the $p$-th-powers-omitting valuation $\hat{v}_t$ (Definition 5), Lemma 6 evaluates $\hat{v}_t(\alpha^N)$ for $p \nmid N$, and Lemma 7 shows that choosing $p \nmid N$ with $N > \hat{v}_t(\alpha^{-1}) / v_t(\alpha) + 1$ restores an exact existential coding of $n \mid_p m$ via $\alpha^{-mN} - \alpha^{-nN} = a^p - a$.
3. Combining these cases yields the Main Theorem (`isExistentiallyUndecidable_laurentSeries_zpowers`), Pheidas' theorem (`pheidas_isExistentiallyUndecidable_posPowers`, `pheidas_isExistentiallyUndecidable_zpowers`), and the intermediate-ring generalization (`isExistentiallyUndecidable_intermediateRing_posPowers`, Remark 10) for $F[t] \subseteq R \subseteq K(\!(t)\!)$.

## Result Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2408_13900.*`) |
|:--- |:--- |
| Introduction: Anscombe–Koenigsmann definability (`main.tex:88, 274`) | `FirstOrder.Ring.laurentValuationRingFormula`, `nonnegPowersFormulaFromZPowers`, `posPowersFormulaFromZPowers` |
| Pheidas' step (I): undecidability of $\mathrm{Th}_{\exists}(\mathbb{N}, 0, 1, +, \mid_p)$ (`main.tex:98–105`) | `Nat.PDvd`, `FirstOrder.Language.isExistentiallyUndecidable_nat_pDivisibility` (in `PaperLib.ModelTheory.Decidability.PDivisibilityCoding`) |
| Pheidas' Theorem (`intro:pheidas_result`, `main.tex:85–88`) | `pheidas_isExistentiallyUndecidable_posPowers`, `pheidas_isExistentiallyUndecidable_zpowers` (+ `completeTheory` corollaries) |
| Remark 1 (`main.tex:111–117`): Frobenius & Artin–Schreier | `artinSchreierMap`, `frobenius_bijective_of_finite`, `frobenius_laurentSeries_injective`, `not_surjective_frobenius_laurentSeries`, `mem_range_frobenius_laurentSeries_iff` |
| Lemma 2 (`lem:p_div_coding`, `main.tex:119–142`) | `pDvd_iff_exists_artinSchreier_of_not_dvd` |
| Remark 3 (`rem:power_of_alpha`, `main.tex:144–150`) | `pDvd_coding_of_eq_pow_prime_pow`, `pDvd_iff_exists_artinSchreier_of_eq_pow_prime_pow` |
| Example 4 (`expl:counter`, `main.tex:156–166`) | `counterAlpha`, `pOmitVal_counterAlphaInv`, `printedWitness_ne_artinSchreier`, `repairedWitness_artinSchreier`, `example4_coding_fails` |
| Definition 5 & Footnote 1 (`def:p_omit_val`, `main.tex:168–180`) | `pOmitVal`, `pOmitVal_eq_coe_iff`, `pOmitVal_eq_top_iff_mem_range_frobenius`, `pOmitVal_one`, `pOmitVal_not_additive_mul` |
| Lemma 6 (`lem:v-hat_t_of_powers`, `main.tex:183–202`) | `pOmitVal_pow_of_not_mem_range_frobenius`, `pOmitVal_pow_of_pos_order` |
| Lemma 7 (`lem:p_div_coding2`, `main.tex:204–245`) | `pDvd_iff_exists_artinSchreier_of_dvd` |
| Remark after Lemma 7 (`main.tex:247`): $N = 2$ in Example 4 | `example4_param_two_suffices` |
| Proposition 8 (`cor:p_div_coding_final`, `main.tex:251–266`) | `exists_eq_pow_prime_pow_not_mem_range_frobenius`, `exists_pDvd_coding_param` |
| Main Theorem (`main.tex:89–91, 270–276`) | `isExistentiallyUndecidable_laurentSeries_zpowers`, `isExistentiallyUndecidable_laurentSeries_posPowers` (+ `completeTheory` corollaries) |
| Remark 10 (`rem:generalise`, `main.tex:278–280`) | `isExistentiallyUndecidable_subring_posPowers`, `polyToLaurentSeries`, `isExistentiallyUndecidable_intermediateRing_posPowers`, `pheidas_isExistentiallyUndecidable_intermediateRing_posPowers` |

## Module Structure

- `Papers/arxiv_2408_13900.lean`: top-level entry module re-exporting the four submodules below.
- `Papers/arxiv_2408_13900/Defs.lean`: canonical indeterminate `laurentT`, power/subgroup predicates, `ringConstPredLang`, Frobenius/Artin–Schreier maps, and `pOmitVal`.
- `Papers/arxiv_2408_13900/PDivCoding.lean`: `p`-divisibility coding results (Lemma 2, Remark 3, Lemma 6, Lemma 7, Proposition 8, and denominator-cleared coding for Remark 10).
- `Papers/arxiv_2408_13900/Counterexample.lean`: Example 4 in `LaurentSeries (ZMod 3)`, witness refutation/repair, and `N = 2` coding check.
- `Papers/arxiv_2408_13900/MainTheorem.lean`: existential definability reduction, Main Theorem, Pheidas' theorem, Remark 10 intermediate-ring theorem, and non-vacuity witnesses (`ZMod 2`, `ZMod 3`, `FractionRing (ZMod 2)`).

Shared paper-independent infrastructure placed in `PaperLib/`:

- `PaperLib/ModelTheory/Algebra/LaurentValuationRing.lean`: parameter-free existential definability of `PowerSeries F` inside `LaurentSeries F` over finite fields (Anscombe–Koenigsmann).
- `PaperLib/ModelTheory/Decidability/ExistentialTheory.lean`: existential definability/interpretability transfer for `IsExistentiallyUndecidable` and `IsUndecidable`.
- `PaperLib/ModelTheory/Decidability/PDivisibility.lean`: `Nat.PDvd` relation, `p`-divisibility language, and Pheidas' existential definition of natural multiplication via $\binom{p^k + 1}{2}$.
- `PaperLib/ModelTheory/Decidability/PDivisibilityCoding.lean`: Matiyasevich/DPRM reduction establishing existential undecidability of $(\mathbb{N}, 0, 1, +, \mid_p)$ and abstract coding transfer.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2408_13900.MainTheorem'
```
