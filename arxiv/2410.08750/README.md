# Strict Copositivity for a Class of 3rd Order Symmetric Tensors (`arXiv:2410.08750v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Strict Copositivity for a Class of 3rd Order Symmetric Tensors*
- **Author(s)**: Min Li, Yisheng Song
- **Copyright**: Copyright © 2024 Min Li, Yisheng Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.08750v1 (`arXiv:2410.08750v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, theorems, lemmas, and corollaries preceding `\end{document}` in `main.tex` (`arXiv:2410.08750v1`), proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical tensor and matrix types (`CubicTensor 3 3 ℝ`, `CubicTensor 3 2 ℝ`, and `Matrix (Fin 3) (Fin 3) ℝ`).

Two un-compiled trailing theorems appearing after `\end{document}` in `main.tex` (lines 443–460) are excluded from the compiled preprint and therefore omitted. Three compiled statement discrepancies identified during verification are documented with compiling Lean counterexamples and proved sharp repairs in [Formalization Notes](#formalization-notes).

## Module Overview

- [`Papers/arxiv_2410_08750.lean`](Papers/arxiv_2410_08750/) — top-level entry module re-exporting all formalization modules.
- [`Preliminaries.lean`](Papers/arxiv_2410_08750/Preliminaries.lean) — Definition 2.1, Theorem 2.2 (strict criterion, non-strict necessity, diagonal-zero boundary counterexample, and sharp non-strict criterion), Lemma 2.3 ($S_{3,2}$ tensors in `{-1, 0, 1}`), Lemma 2.4 ($3 \times 3$ symmetric matrix copositivity and strict copositivity), index-permutation equivalences (`permTensor`), and 2-variable principal subtensors (`subtensorTwo`).
- [`SymmetricThreeByThree.lean`](Papers/arxiv_2410_08750/SymmetricThreeByThree.lean) — Theorems 3.1, 3.2, and 3.3 and Corollary 3.4: analytic necessary and sufficient strict copositivity criteria for symmetric $3 \times 3 \times 3$ tensors with entries in `{-1, 0, 1}` (and `{-1, 1}`).
- [`CriteriaAndInequalities.lean`](Papers/arxiv_2410_08750/CriteriaAndInequalities.lean) — Corollary 3.5 (valid strict ternary cubic inequalities (1)–(3), counterexamples for duplicated-term lines (4)–(5), repaired inequalities, `x₂² x₃ ↔ x₂ x₃²` interchange, and triadic cyclic exchange), Corollaries 3.6–3.7, Corollary 3.8 (counterexample to bullet 2, sharp repair, and valid bullets 1, 3, 4, 5), Corollary 3.9, and concrete inhomogeneous non-vacuity witnesses.

## Source Correspondence

| Preprint Item | Lean Declaration(s) |
| :--- | :--- |
| Definition 2.1 | `def21_copositive_iff`, `def21_strictlyCopositive_iff` |
| Theorem 2.2 | `thm22_strict`, `thm22_nonStrict_necessity`, `thm22_nonStrict_counterexample`, `thm22_nonStrict` |
| Lemma 2.3 | `lem23` |
| Lemma 2.4 | `lem24_nonStrict`, `lem24_strict` |
| Theorem 3.1 | `thm31` |
| Theorem 3.2 | `thm32` |
| Theorem 3.3 | `thm33` |
| Corollary 3.4 | `cor34`, `cor34_non_vacuous_neg123` |
| Corollary 3.5 | `cor35_ineq1`, `cor35_ineq1_swap`, `cor35_ineq2`, `cor35_ineq2_swap`, `cor35_ineq3`, `cor35_ineq4_counterexample`, `cor35_ineq5_counterexample`, `cor35_ineq4_repaired_left`, `cor35_ineq4_repaired_left_swap`, `cor35_ineq4_repaired_right`, `cor35_ineq4_repaired_right_swap`, `cor35_ineq5_repaired`, `cor35_ineq5_repaired_swap`, `cor35_triadic_exchange`, `cor35_perm_exchange` |
| Corollary 3.6 | `cor36`, `cor36_non_vacuous_inhomogeneous` |
| Corollary 3.7 | `cor37`, `cor37_cor38_cor39_non_vacuous_inhomogeneous` |
| Corollary 3.8 | `cor38_bullet2_counterexample`, `cor38_repaired`, `cor38_bullets_valid`, `cor37_cor38_cor39_non_vacuous_inhomogeneous` |
| Corollary 3.9 | `cor39`, `cor37_cor38_cor39_non_vacuous_inhomogeneous` |

## Formalization Notes

All items below refer strictly to the compiled text before `\end{document}` in `main.tex` (`arXiv:2410.08750v1`).

### 1. Theorem 2.2 (`main.tex` L78–84): Non-strict sufficiency at vanishing diagonals

- **Preprint statement**: Theorem 2.2 (citing Schmidt–Heß [1988] and Qi–Song–Zhang [2022]) states for $\mathcal{A} = (a_{ijk}) \in S_{3,2}$ that $\mathcal{A}$ is copositive if and only if $a_{111} \ge 0$, $a_{222} \ge 0$, and either $a_{112} \ge 0, a_{122} \ge 0$ or $\Delta := 4 a_{111} a_{122}^3 + 4 a_{112}^3 a_{222} + a_{111}^2 a_{222}^2 - 6 a_{111} a_{112} a_{122} a_{222} - 3 a_{112}^2 a_{122}^2 \ge 0$.
- **Discrepancy**: While strict copositivity (`thm22_strict`) and non-strict necessity (`thm22_nonStrict_necessity`) hold as written, non-strict sufficiency fails when a diagonal entry vanishes ($a_{111} = 0$ or $a_{222} = 0$), because $\Delta \ge 0$ degenerates at $a_{111} = a_{112} = 0$ even when $a_{122} < 0$. Specifically, for $\mathcal{A} \in S_{3,2}$ with $(a_{111}, a_{112}, a_{122}, a_{222}) = (0, 0, -1, 1)$, we have $a_{111} \ge 0$, $a_{222} \ge 0$, and $\Delta = 0$, yet $\mathcal{A}(1,1)^\top{}^3 = -2 < 0$. (Schmidt–Heß [1988] handles the $a_{111}=0$ and $a_{222}=0$ boundary cases via separate quadratic conditions.)
- **Lean witness & sharp repair**: Disproved by `Papers.arxiv_2410_08750.thm22_nonStrict_counterexample` (via `CubicTensor.s32BoundaryNonCoposWitness`) and proved with explicit $a_{111} = 0$ and $a_{222} = 0$ quadratic boundary branches in `Papers.arxiv_2410_08750.thm22_nonStrict`.

### 2. Corollary 3.5, lines (4) and (5) (`main.tex` L314–315): Duplicated $x_1^2 x_3$ terms

- **Preprint statement**: Lines (4) and (5) of Corollary 3.5 read
  $$(x_1 + x_2 + x_3)^3 > 6 x_1 x_2 x_3 + 3 x_1^2 x_3 + 6 x_1^2 x_3 + 6 x_2^2 x_3,$$
  $$(x_1 + x_2 + x_3)^3 > 6 x_1^2 x_3 + 6 x_1^2 x_3 + 6 x_2^2 x_3.$$
- **Discrepancy**: Both printed right-hand sides duplicate the monomial $x_1^2 x_3$ and omit $x_1^2 x_2$. Evaluating at $(x_1, x_2, x_3) = (2, 0, 1) \in \mathbb{R}_+^3 \setminus \{0\}$ gives $(2+0+1)^3 = 27$, whereas the printed right-hand sides evaluate to $36$ and $48$, respectively.
- **Lean witness & sharp repair**: Falsified in `Papers.arxiv_2410_08750.cor35_ineq4_counterexample` and `Papers.arxiv_2410_08750.cor35_ineq5_counterexample`. Replacing one $x_1^2 x_3$ monomial by $x_1^2 x_2$ (matching Theorems 3.2 and 3.3) yields the sharp strict inequalities proved in `Papers.arxiv_2410_08750.cor35_ineq4_repaired_left`, `Papers.arxiv_2410_08750.cor35_ineq4_repaired_right`, `Papers.arxiv_2410_08750.cor35_ineq5_repaired`, and their $x_2^2 x_3 \leftrightarrow x_2 x_3^2$ and triadic variants.

### 3. Corollary 3.8, bullet 2 (`main.tex` L364–365): Sign of $a_{stt}$ lower bound

- **Preprint statement**: Under $a_{iii} > 0$, $a_{123} \ge -\sqrt[3]{a_{111} a_{222} a_{333}}$, $a_{rss} \ge \sqrt[3]{a_{rrr} a_{sss}^2}$, and $a_{rtt} \ge \sqrt[3]{a_{rrr} a_{ttt}^2}$, bullet 2 assumes:
  $$a_{rrs} \ge -\sqrt[3]{a_{rrr}^2 a_{sss}}, \quad a_{rrt} \ge 0, \quad a_{sst} \ge \sqrt[3]{a_{sss}^2 a_{ttt}}, \quad a_{stt} \ge -\sqrt[3]{a_{sss} a_{ttt}^2}.$$
- **Discrepancy**: The minus sign on $a_{stt} \ge -\sqrt[3]{a_{sss} a_{ttt}^2}$ allows $a_{sst} + a_{stt} = 0$ while $a_{rrs} + a_{rrt} = -1 < 0$ and $a_{123} = -1$. The symmetric $\{-1, 0, 1\}$-tensor with $(r,s,t) = (1,2,3)$, $a_{111} = a_{222} = a_{333} = a_{122} = a_{133} = a_{223} = 1$, $a_{113} = 0$, and $a_{112} = a_{233} = a_{123} = -1$ satisfies every standing and local assumption of bullet 2, yet evaluates to $-2 < 0$ at $\mathbf{x} = (2, 1, 1)^\top$. (Note that Theorem 3.1 case (2), on which Corollary 3.8 relies, requires both $a_{sst} = 1$ and $a_{stt} = 1$.)
- **Lean witness & sharp repair**: Falsified in `Papers.arxiv_2410_08750.cor38_bullet2_counterexample` and repaired by strengthening the fourth inequality to $a_{stt} \ge \sqrt[3]{a_{sss} a_{ttt}^2}$ in `Papers.arxiv_2410_08750.cor38_repaired` (while `Papers.arxiv_2410_08750.cor38_bullets_valid` confirms bullets 1, 3, 4, and 5 as printed).
