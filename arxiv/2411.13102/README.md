# Formalization of `arXiv:2411.13102v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Milutin Obradović and Nikola Tuneski, *Improvements of certain results of the class $\mathcal{S}$ of univalent functions* (`arXiv:2411.13102v1`), covering every theorem, sharpness witness, and auxiliary optimization bound in the paper.

## Formalization Notes

The notes below record discrepancies found in the compiled source `main.tex` (`arXiv:2411.13102v1`) together with compiling Lean counterexamples on functions in `Complex.IsSchlicht` and the verified repairs used in our formalization.

### 1. Missing Factor of `4` in `\eqref{eq 27}` and `F_5` (`main.tex` lines 573–592)

- **Printed statement (`arXiv:2411.13102v1`, proof of Theorem 5(v), line 573)**:
  In the $a_3 = 0$ expansion of $H_3(1) = -a_4^2 - a_5 a_2^2$, substituting $a_2 = 2\omega_{11}$, $a_4 = 2\omega_{15} - 5\omega_{11}^3$, and $a_5 = 2\omega_{17} + 6\omega_{11}\omega_{15} - \frac{25}{4}\omega_{11}^4$ gives:
  $$H_3(1) = -\omega_{15}^2 - 4\omega_{11}^3\omega_{15} - 8\omega_{11}^2\omega_{17},$$
  which omits a factor of $4$ on the leading term $-\omega_{15}^2$ and propagates to the coefficient $\frac{1}{5}$ in lines 579–592 (`F_5(x)` and its numerical maximum at $x \approx 0.458573$).
- **Counterexample (`Papers/arxiv_2411_13102/VanishingCoeffBounds.lean`)**:
  For `quarticCounterexample` $f(z) = z + \frac{1}{4}z^4$, we prove `isSchlicht_quarticCounterexample` (via the Noshiro–Warschawski criterion $\mathrm{Re}(f'(z)) = 1 + \mathrm{Re}(z^3) > 0$ on $\mathbb{D}$) and $a_3 = 0$ (`taylorCoeffZero_quarticCounterexample_three`), with $\omega_{11} = 0$ and $\omega_{15} = \frac{1}{8}$. Then $H_3(1)(f) = -a_4^2 = -\frac{1}{16}$, whereas the printed formula evaluates to $-\frac{1}{64}$ (`eq27_counterexample`).
- **Amended identity & preservation of Theorem 5(v)**:
  Theorem `taylorHankelDet_three_one_a3_zero_eq_grunsky` proves the exact identity
  $$H_3(1) = -4\omega_{15}^2 - 4\omega_{11}^3\omega_{15} - 8\omega_{11}^2\omega_{17}.$$
  Theorem 5(v)'s stated bound $|H_3(1)| < 0.6647958756$ (`th5_part5`) nevertheless holds unconditionally for all $f \in \mathcal{S}$ with $a_3 = 0$, proved in `AuxiliaryMaxima.norm_H3_a3_zero_lt` by coupling $5|\omega_{15}|^2 + 7|\omega_{17}|^2 \le 1 - x^2 - \frac{27}{4}x^4$ with the third-column Grunsky estimate $|\omega_{33}| = |\omega_{15} + \frac{11}{6}x^3| \le \frac{1}{3}\sqrt{1 - \frac{27}{4}x^4}$ after unit-scalar rotation of $a_2$.

### 2. Intermediate Display Misprints in the Proof of Theorem 6(i) (`main.tex` lines 626, 628)

- **Printed statements (`arXiv:2411.13102v1`, proof of Theorem 6(i))**:
  - Line 626 drops the coefficient $2$ on $|\omega_{15}|$ from line 625, writing $|a_4| - |a_3| \le |\omega_{15}| + 4|\omega_{11}||\omega_{13}| + |\omega_{11}|^3$.
  - Line 628 prints $+\,|\omega_{13}|^3$ in place of $+\,|\omega_{11}|^3$ before line 636 restores the intended function $F_6(x,y) = \frac{2}{\sqrt{5}}\sqrt{1 - x^2 - 3y^2} + 4xy + x^3$.
- **Counterexamples (`Papers/arxiv_2411_13102/CoeffDifferences.lean`)**:
  - `th6_line626_counterexample`: for `quarticCoeffDiffExample` ($f(z) = z + \frac{1}{4}z^4 \in \mathcal{S}$), $\omega_{11} = \omega_{13} = 0$ and $\omega_{15} = \frac{1}{8}$, so $|\omega_{15}| + 4|\omega_{11}||\omega_{13}| + |\omega_{11}|^3 = \frac{1}{8} < \frac{1}{4} = |2\omega_{15} + 4\omega_{11}\omega_{13} + \omega_{11}^3|$.
  - `th6_line628_koebe_counterexample`: for `Complex.koebeFun` $\in \mathcal{S}$, $\omega_{11} = 1$ and $\omega_{13} = \omega_{15} = 0$, so the line-628 expression evaluates to $0 < 1 = |2\omega_{15} + 4\omega_{11}\omega_{13} + \omega_{11}^3|$.
- **Formalization**:
  Retaining $2|\omega_{15}| + 4|\omega_{11}||\omega_{13}| + |\omega_{11}|^3 \le F_6(|\omega_{11}|, |\omega_{13}|)$ yields `th6_part1` ($|a_4| - |a_3| < 1.75186$).

## Source & Attribution

- **Title**: *Improvements of certain results of the class $\mathcal{S}$ of univalent functions*
- **Author(s)**: Milutin Obradović, Nikola Tuneski
- **Copyright**: Copyright © 2024 Milutin Obradović, Nikola Tuneski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.13102 (`arXiv:2411.13102v1`); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes Theorems 1–6 (both the cited results from Obradović–Thomas–Tuneski [OTT] and the paper's new improvements Theorems 4–6), the post-Theorem 6(ii) comparison remark, sharpness and non-vacuity witnesses (`Complex.koebeFun`, `z / (1 - z ^ 2)`, `z + (1/4) z^2`), the general and odd Grunsky inequalities, and Lebedev's six polynomial relations for the odd square-root lift `Complex.oddSqrtLift f`.
- **Formalization notes**: Three intermediate displayed equations/inequalities in the proofs of `arXiv:2411.13102v1` (`\eqref{eq 27}` / $F_5$ and lines 626, 628 in the proof of Theorem 6(i)) contain typographical slips (illustrated by explicit schlicht polynomials) that do not affect the validity of the main theorems; see `## Formalization Notes`.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2411_13102`)

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2411_13102.lean`](Papers/arxiv_2411_13102/) | Root module exporting the paper formalization |
| [`AuxiliaryMaxima.lean`](Papers/arxiv_2411_13102/AuxiliaryMaxima.lean) | Calculus-free algebraic upper bounds and witnesses for $F_1, F_2, F_3, F_4, F_6$, plus the coupled third-column bound `norm_H3_a3_zero_lt` |
| [`VanishingCoeffBounds.lean`](Papers/arxiv_2411_13102/VanishingCoeffBounds.lean) | Hankel determinants $H_2(2), H_3(1)$, Theorems 1, 2, 4, 5, odd Koebe sharpness, repaired `\eqref{eq 27}`, and `quarticCounterexample` |
| [`CoeffDifferences.lean`](Papers/arxiv_2411_13102/CoeffDifferences.lean) | Theorems 3 and 6(i)–(ii), post-Theorem 6(ii) remark, Koebe/odd-Koebe witnesses, and counterexamples for lines 626 and 628 |

### Shared Library Prerequisites (`PaperLib.Analysis.UnivalentFunctions`)

| Module | Contents |
|:--- |:--- |
| [`Grunsky.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/UnivalentFunctions/Grunsky.lean) | Symmetric Grunsky logarithm `Complex.grunskyLog` and coefficients `Complex.grunskyCoeff` on `Complex.IsSchlicht` |
| [`FaberGrunsky.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/UnivalentFunctions/FaberGrunsky.lean) | Faber polynomials and the Faber–Grunsky generating identity |
| [`GrunskyInequality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/UnivalentFunctions/GrunskyInequality.lean) | Finite and infinite-series Grunsky inequality (`\eqref{eq 4}`) via area theorem |
| [`FeketeSzegoUnivalent.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/UnivalentFunctions/FeketeSzegoUnivalent.lean) | Fekete–Szegö bound `\|a_3 - a_2 ^ 2\| ≤ 1` (`Complex.norm_iteratedDeriv_three_div_six_sub_sq_le_one`) |
| [`LebedevGrunsky.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/UnivalentFunctions/LebedevGrunsky.lean) | Odd square-root lift `Complex.oddSqrtLift`, parity vanishing, odd Grunsky inequality (`\eqref{eq 6}`, `\eqref{eq 8}`, `\eqref{eq 9}`), third-column bound, and Lebedev's six relations (`\eqref{eq 7}`) |

## Result Mapping

| Source Result (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2411_13102`) |
|:--- |:--- |
| Equations `\eqref{eq 2}`, `\eqref{eq 3}` | `taylorHankelDet_two_two`, `taylorHankelDet_three_one_eq_paper` |
| Equations `\eqref{eq 4}`, `\eqref{eq 6}`–`\eqref{eq 9}` | `PaperLib.Analysis.UnivalentFunctions.{GrunskyInequality,LebedevGrunsky}` |
| Theorem 1(i)–(v) ($a_2 = 0$, ) | `th1_part1` – `th1_part5` |
| Theorem 2(i)–(v) ($a_3 = 0$, ) | `th2_part1` – `th2_part5` |
| Theorem 3 | `th3_coeff_diff` |
| Theorem 4(i)–(ii) ($a_2 = 0$, ) | `th4_part1`, `th4_part2`, `th4_part2_le` |
| Odd Koebe sharpness (line 436) | `oddKoebeFun`, `isSchlicht_oddKoebeFun`, `norm_taylorCoeffZero_oddKoebeFun_three`, `norm_taylorHankelDet_oddKoebeFun_two_two` |
| Theorem 5(i)–(v) ($a_3 = 0$, ) | `th5_part1` – `th5_part5` |
| Repaired `\eqref{eq 27}` & counterexample | `taylorHankelDet_three_one_a3_zero_eq_grunsky`, `quarticCounterexample`, `eq27_counterexample` |
| Theorem 6(i)–(ii) & Remark | `th6_part1`, `th6_part2`, `th6_part2_lt_remark`, `th6_part2_enclosure` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2411_13102'
```
