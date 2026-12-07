# A Family of New Formulas for the Euler-Mascheroni Constant (`arXiv:2405.12246v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Noah Ripke, *"A Family of New Formulas for the Euler-Mascheroni
Constant"* (`arXiv:2405.12246v1`).

## Formalization Notes

No mathematical discrepancies were found in the compiled LaTeX source
(`main.tex`, `arXiv:2405.12246v1`). The following standard
notational conventions from the source are made explicit in the Lean 4 statements:

1. **Asymptotic shorthand in Theorem 2.1 (`main.tex`, lines 86 and 97)**:
   The display on line 86 writes $\lim_{n \to \infty} E(n) = \lim_{n \to \infty} e^\gamma n$ as
   informal shorthand for asymptotic equivalence $E(n) \sim e^\gamma n$, which line 97 in the
   proof states explicitly as the convergent ratio limit $\lim_{n \to \infty} E(n) / n = e^\gamma$
   (`Papers.arxiv_2405_12246.tendsto_eHarmonic_div_nat`).

2. **Positivity of the index parameter $k$ in $L(n, k)$ (`main.tex`, lines 180 and 193)**:
   In $L(n, k) = H_n + \ln\bigl(e^{\sum_{i=1}^k \frac{1}{n+i}} - 1\bigr) - \ln(k)$, the sum
   $\sum_{i=1}^k$ and $\ln(k)$ assume $k \ge 1$ (`hk : 1 ≤ k` in
   `Papers.arxiv_2405_12246.tendsto_diffFormula_atTop_left` and `diffFormula_eq_log_div`).

3. **Positivity of the index parameter $n$ in $P(n, k)$ (`main.tex`, lines 236 and 255)**:
   In $P(n, k) = H_{n+k} - \frac{1}{k+1}\sum_{i=1}^k \frac{i}{n+i} - \frac{1}{k+1}\ln\bigl(\frac{(n+k)!}{(n-1)!}\bigr)$,
   the factorial $(n - 1)!$ assumes $n \ge 1$ (`hn : 1 ≤ n` in
   `Papers.arxiv_2405_12246.tendsto_prodFormula_atTop_right`).

## Source & Attribution

- **Title**: *A Family of New Formulas for the Euler-Mascheroni Constant*
- **Author(s)**: Noah Ripke
- **Copyright**: Copyright © 2024 Noah Ripke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.12246 (`arXiv:2405.12246v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, and numbered limit formulas in Sections 2–4
of `arXiv:2405.12246v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
built on `Real.eulerMascheroniConstant`, `harmonic`, and `Real.tendsto_harmonic_sub_log` from
`Mathlib.NumberTheory.Harmonic.EulerMascheroni`, together with Stirling's factorial remainder
bounds from `PaperLib.Analysis.SpecialFunctions.StirlingBinet`.

## Module & Theorem Map

| Paper item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 2, `E(n) = e^{H_n}` (line 49) | `Basic` | `Papers.arxiv_2405_12246.eHarmonic` |
| Section 2, Theorem 2.1 (lines 78–100) | `Basic` | `tendsto_eHarmonic_div_nat`, `tendsto_eHarmonic_succ_sub`, `tendsto_eHarmonic_add_sub` |
| Section 3.1, Equation (1) (lines 108–122) | `NovelFormulas` | `tendsto_formula_one` |
| Section 3.1, `e^{1/(x+1)} - 1 ~ 1/x` (line 123) | `NovelFormulas` | `tendsto_exp_inv_add_one_sub_one_mul_nat` |
| Section 3.2, Equation (2) & intermediate limit (lines 131–145) | `NovelFormulas` | `tendsto_two_mul_formula_two`, `tendsto_formula_two` |
| Section 3.2, leftover-removed formula (lines 147–169) | `NovelFormulas` | `tendsto_formula_two_without_leftover` |
| Section 4.1, `L(n, k)` & Equation (3) (lines 178–195) | `Basic`, `FormulaFamilies` | `diffFormula`, `diffFormula_one_eq`, `tendsto_diffFormula_atTop_left` |
| Section 4.1, `lim_{k → ∞} L(n, k) = γ` (lines 199–220) | `FormulaFamilies` | `tendsto_diffFormula_atTop_right` |
| Section 4.1, Equation (4) (lines 224–227) | `FormulaFamilies` | `tendsto_formula_four` |
| Section 4.2, `P(n, k)` & Equation (5) (lines 234–251) | `Basic`, `FormulaFamilies` | `prodFormula`, `prodFormula_at_one_eq`, `tendsto_prodFormula_atTop_left` |
| Section 4.2, `lim_{k → ∞} P(n, k) = γ` (lines 253–279) | `FormulaFamilies` | `tendsto_prodFormula_atTop_right` |
| Section 4.2, `n = 1` specialization & Equation (6) (lines 281–290) | `FormulaFamilies` | `tendsto_prodFormula_one_atTop`, `tendsto_formula_six` |

## Building

```bash
lake build
```
