# Formalization of `arxiv-2406.03446`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Statement Discrepancies & Formalization Notes for `arxiv-2406.03446`

Paper: Mohamed Jleli, Cristina Maria Păcurar, and Bessem Samet, *"Fixed point results for contractions of polynomial type"*, Demonstratio Mathematica 58(1) (2025), `arXiv:2406.03446v1` (`main.tex`).

---

### 1. Theorem 3.3 (`main.tex`, lines 549–603)

### (1) Exact Source Location
- **Statement**: Section 3, Theorem 3.3 (`main.tex:549`, lines 549–559).
- **Proof step**: Equation (3.2) (`main.tex:572`, lines 566–573).

### (2) Mathematical Explanation & Counterexamples
Throughout `main.tex` (explicitly in (2.10) on line 347, (3.6) on line 717, and line 768), the zeroth distance power satisfies $d^0(u, v) = 1$ for all $u, v \in X$, including on the diagonal $u = v$ (in particular, on line 717 the $i = 0$ right-hand term of (3.1) with $L_0 = 1$ is written verbatim as $a_0(x, y)(1 + 1) = 2 a_0(x, y)$).

In the proof of Theorem 3.3 (lines 566–573), substituting $(x, y) = (z_0, z_1)$ with $z_1 = T z_0$ into (3.1) yields $d(z_1, T z_0) = 0$. While $L_i d^i(z_1, T z_0) = 0$ for every $i \in \{1, \dots, k\}$, at $i = 0$ one has $L_0 d^0(z_1, T z_0) = L_0 \cdot 1 = L_0 > 0$. Consequently, the right-hand side of (3.1) along consecutive Picard iterates evaluates to
$$\lambda (1 + L_0) a_0(z_n, z_{n+1}) + \lambda \sum_{i=1}^k a_i(z_n, z_{n+1}) \, d^i(z_n, z_{n+1}),$$
rather than $\lambda \sum_{i=0}^k a_i(z_n, z_{n+1}) \, d^i(z_n, z_{n+1})$ as written in (3.2) (line 572).

Without an additional condition controlling $\lambda (1 + L_0)$ (or assuming $a_0 \equiv 0$), the stated universal conclusion of Theorem 3.3 does not hold:

1. **Supercritical counterexample ($\lambda(1 + L_0) > 1$, even on $X = \mathbb{R}$ with $k = 1$, $j = 1$, and smooth $T$)**:
   Let $X = \mathbb{R}$ with $d(x, y) = |x - y|$ (nonempty and complete) and $T(x) = x + 1$ (continuous, hence Picard-continuous, with $\mathrm{Fix}(T) = \emptyset$). Set $k = 1$, $\lambda = \frac{1}{2} \in (0, 1)$, $L_0 = 3 > 0$, $L_1 = 1 > 0$, $a_0(x, y) = 1 + |x - y| \ge 0$, and $a_1(x, y) = 1 \ge A_1 = 1 > 0$ ($j = 1$). Since $d(Tx, Ty) = |x - y|$ and $\lambda(1 + L_0) = 2$, for all $x, y \in \mathbb{R}$,
   $$a_0(Tx, Ty) + d(Tx, Ty) = 1 + 2|x - y| < 2 + \frac{5}{2}|x - y| + \frac{1}{2}|y - x - 1| = \frac{1}{2}\Bigl[a_0(x, y)(1 + 3) + d(x, y) + d(y, Tx)\Bigr].$$
   Every hypothesis of Theorem 3.3 holds, yet $\mathrm{Fix}(T) = \emptyset$, so $T$ is not a weakly Picard operator.

2. **Critical-boundary counterexample ($\lambda(1 + L_0) = 1$ with $j = 2$)**:
   Even at the critical boundary $\lambda(1 + L_0) = 1$ (which holds in Example 3.8 with $\lambda = \frac{1}{2}$, $L_0 = 1$, $j = 1$), Theorem 3.3 does not hold for $j = 2$. Let $H_n := \sum_{r=0}^{n-1} \frac{1}{r + 1}$ ($n \in \mathbb{N}$) and equip $X := \{H_n : n \in \mathbb{N}\} \subseteq \mathbb{R}$ with the Euclidean subspace metric. Because $(H_n)_{n \ge 0}$ is strictly increasing and unbounded with isolated points ($|H_m - H_n| \ge \frac{1}{n + 1}$ for $m \ne n$), $X$ is closed and discrete in $\mathbb{R}$, hence a nonempty complete metric space on which the shift $T(H_n) := H_{n+1}$ is continuous (hence Picard-continuous) and fixed-point-free. Setting $k = 2$, $\lambda = \frac{1}{2}$, $L_0 = 1$ ($\lambda(1 + L_0) = 1$), $L_1 = 1$, $L_2 = 4$, $a_0(H_m, H_n) := \frac{4}{n + 1}$, $a_1 \equiv 0$, and $a_2 \equiv 1$ ($j = 2$, $A_2 = 1$), the bound $|H_{m+1} - H_{n+1}|^2 \le 2|H_n - H_{m+1}|^2 + \frac{2}{(n+1)^2}$ and $\frac{2}{(n+1)^2} \le \frac{4}{n+1} - \frac{4}{n+2}$ give (3.1) for all $x, y \in X$, yet $\mathrm{Fix}(T) = \emptyset$.

### (3) Compiling Lean Counterexamples (inside `Papers.arxiv_2406_03446`)
- `isAlmostPolynomialContractionWith_add_one`, `exists_counterexample_unrepaired_almostPolynomial`, and `not_forall_unrepaired_almostPolynomial_isWeaklyPicardOperator` in `Papers/arxiv-2406.03446/AlmostPolynomialExamples.lean` (counterexample to the exact universal statement of unmodified Theorem 3.3 on $X = \mathbb{R}$ with $k = 1, j = 1$).
- `isAlmostPolynomialContractionWith_harmonicShiftMap`, `not_isWeaklyPicardOperator_harmonicShiftMap`, and `exists_critical_boundary_counterexample_deg_two` in `Papers/arxiv-2406.03446/AlmostPolynomialExamples.lean` (proving boundary sharpness at $\lambda(1 + L_0) = 1$ when $j = 2$).

### (4) Sharp Amended Theorems (inside `Papers.arxiv_2406_03446`)
In `Papers/arxiv-2406.03446/AlmostPolynomial.lean`, Theorem 3.3 is proved across all three sharp regimes and unified in `IsAlmostPolynomialContractionWith.isWeaklyPicardOperator_repaired`:
- **Subcritical zeroth-degree regime (`lam * (1 + L 0) < 1`, arbitrary $j \in \{1, \dots, k\}$)**: `IsAlmostPolynomialContractionWith.isWeaklyPicardOperator_of_mul_add_lt_one` (geometric Lyapunov decay with rate $\mu = \lambda(1 + L_0) \in (0, 1)$).
- **Critical first-degree regime (`(j : ℕ) = 1 ∧ lam * (1 + L 0) ≤ 1`)**: `IsAlmostPolynomialContractionWith.isWeaklyPicardOperator_of_deg_one` (telescoping Lyapunov summability $(1 - \lambda) A_1 \sum_{n=0}^\infty d(z_n, z_{n+1}) \le V_0 < \infty$, which validates **Example 3.8**, proved in `Papers/arxiv-2406.03446/AlmostPolynomialExamples.lean`, where $j = 1$, $\lambda = \frac{1}{2}$, and $L_0 = 1$).
- **Vanishing zeroth-degree regime (`∀ x y, a 0 x y = 0`, arbitrary $j \in \{1, \dots, k\}$ and arbitrary $L_0 > 0$)**: `IsAlmostPolynomialContractionWith.isWeaklyPicardOperator_of_zero_base` (geometric decay with rate $\lambda \in (0, 1)$, which validates **Corollary 3.5** and **Example 3.7** unconditionally without any restriction on $L_0$).

---

### 2. Non-Statement Proof/Display Notes (No Repair Hypothesis Needed)

- **Theorem 2.2 proof (`main.tex`, line 201)**: The display writes $d^j(z_n, z_{n+m}) \le \sum_{r=0}^{m-1} d^j(z_{n+r}, z_{n+r+1})$, whereas $(u + v)^j \le u^j + v^j$ does not hold for $j \ge 2$. Taking real $(1/j)$-th powers *first* in (2.4) ($d(z_n, z_{n+1}) \le \sigma_{j,0}^{1/j} (\lambda^{1/j})^n$ with $\lambda^{1/j} \in (0, 1)$) yields a geometric step bound directly, so **Theorem 2.2 and Theorem 2.10 hold unconditionally as stated** (`IsPolynomialContractionWith.cauchySeq_iterate` in `Papers/arxiv-2406.03446/PolynomialContraction.lean`).
- **Example 3.8, Case 4 (`main.tex`, line 768)**: At $x = y = 1$ with $T(1) = 0$, the display writes $a_0(0, 0) + d(1, 1)$ in place of $a_0(0, 0) + d(0, 0)$; both equal $1 + 0 = 1$, so **Example 3.8 holds as stated**.

Theorem 3.3 (`main.tex`, lines 549–603) omits the factor $1 + L_0$ arising from $d^0(z_1, T z_0) = 1$ in (3.2) (line 572). Compiling counterexamples on $\mathbb{R}$ ($k = 1, j = 1, \lambda(1 + L_0) = 2$) and on the harmonic partial-sum space `HarmonicRange` ($k = 2, j = 2, \lambda(1 + L_0) = 1$) together with the sharp three-regime amended theorem (`IsAlmostPolynomialContractionWith.isWeaklyPicardOperator_repaired`) are proved in `Papers/arxiv-2406.03446/AlmostPolynomial.lean` and `Papers/arxiv-2406.03446/AlmostPolynomialExamples.lean`, and documented in `README.md` (`## Formalization Notes`). All other results in the paper (including Corollary 3.5, Example 3.7, and Example 3.8) hold unconditionally as stated.

## Source & Attribution

- **Title**: *Fixed point results for contractions of polynomial type*
- **Author(s)**: Mohamed Jleli, Cristina Maria Pacurar, Bessem Samet
- **Copyright**: Copyright © 2024 Mohamed Jleli, Cristina Maria Pacurar, Bessem Samet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.03446 (`arXiv:2406.03446v1`); DOI: https://doi.org/10.1515/dema-2025-0098; Demonstratio Mathematica 58(1) 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint (`main.tex` and `SOURCE_LICENSE.txt`). No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Architecture

This directory contains a complete, `sorry`-free Lean 4 (`module` system) formalization under standard Lean axioms of every definition, theorem, proposition, corollary, remark, and example in `main.tex` (`arXiv:2406.03446v1`, with Theorem 3.3 disproved as originally stated on shared carriers and proved in sharp amended form across all three valid regimes):

1. **`Papers/arxiv-2406.03446/PicardPreliminaries.lean`**:
   - `DiscreteMetric α`: canonical unit discrete metric space ($d(x, y) = 0$ if $x = y$, $1$ if $x \ne y$) inducing `DiscreteUniformity`, `DiscreteTopology`, `CompleteSpace`, and `[Finite α] → CompactSpace` without requiring `[DecidableEq α]`.
   - `IsPicardContinuous`: Definition 2.8, metric characterization `isPicardContinuous_iff_dist_tendsto_zero`, continuity implication `IsPicardContinuous.of_continuous`, fixed-point persistence `IsPicardContinuous.isFixedPt_of_tendsto_iterate`, and Example 2.9 (`picardDiscontinuousIccMap`) separating Picard continuity from continuity on $[a, b]$.
   - `IsWeaklyPicardOperator` (Definition 3.2) and `IsPicardOperator`: Rus's operator hierarchy, Banach contraction bridge `IsPicardOperator.of_contractingWith`, and Berinde orbit convergence `exists_fixedPt_tendsto_iterate_of_berinde`.
2. **`Papers/arxiv-2406.03446/PolynomialContraction.lean`**:
   - Section 1 (inequality (1.1), Kannan contraction recall `IsKannanContraction`, Definition 1.1 `IsStrictAlmostContraction`, and Theorem 1.2).
   - Section 2 theory (Definition 2.1, Theorem 2.2, Proposition 2.3, Corollary 2.4, Corollary 2.5, Remark 2.6 on Banach recovery, and Theorem 2.10).
3. **`Papers/arxiv-2406.03446/PolynomialContractionExamples.lean`**:
   - Example 2.7 (`fourPointPolyMap`), Example 2.11 (`iccQuarterStepMap`), and concrete intended-domain joint non-vacuity witnesses (`nonvacuity_*`) for Sections 1 and 2.
4. **`Papers/arxiv-2406.03446/AlmostPolynomial.lean`**:
   - Section 3 theory (Definition 3.1, sharp three-regime amended Theorem 3.3 `IsAlmostPolynomialContractionWith.isWeaklyPicardOperator_repaired`, Proposition 3.4, Corollary 3.5, and Remark 3.6 on Berinde recovery).
5. **`Papers/arxiv-2406.03446/AlmostPolynomialExamples.lean`**:
   - Shared-carrier compiling counterexamples to unmodified Theorem 3.3 (supercritical on $\mathbb{R}$ and critical-boundary $j = 2$ on `HarmonicRange`), Example 3.7 (`threePointAlmostMap`), Example 3.8 (`iccQuarterAlmostStepMap`), and concrete `nonvacuity_*` witnesses for Section 3.

---

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2406_03446` | Status |
|:--- |:--- |:--- |
| Banach contraction principle (inequality (1.1), lines 84–96) | `IsPicardOperator.of_contractingWith`, `continuous_of_banach_contraction`, `isPicardOperator_of_banach_contraction`, `existsUnique_fixedPt_of_banach_contraction` | Proved (standard Lean axioms) |
| Kannan contraction recall (lines 97–101) | `IsKannanContraction`, `IsKannanContraction.isStrictAlmostContraction`, `IsKannanContraction.isPicardOperator`, `nonvacuity_isKannanContraction` | Proved (standard Lean axioms) |
| Definition 1.1 (lines 102–108) | `IsStrictAlmostContraction`, `isStrictAlmostContraction_iff` | Defined |
| Theorem 1.2 (lines 112–119) | `IsStrictAlmostContraction.isWeaklyPicardOperator`, `IsStrictAlmostContraction.nonempty_fixedPoints`, `IsStrictAlmostContraction.exists_fixedPt_tendsto_iterate`, `nonvacuity_isStrictAlmostContraction` | Proved (standard Lean axioms) |
| Definition 2.1 (lines 129–135) | `IsPolynomialContractionWith`, `IsPolynomialContraction` | Defined |
| Theorem 2.2 (lines 141–151) | `IsPolynomialContractionWith.isPicardOperator_of_continuous`, `IsPolynomialContractionWith.existsUnique_fixedPt_of_continuous`, `nonvacuity_polynomialContraction_continuous` | Proved (standard Lean axioms) |
| Proposition 2.3 (lines 245–259) | `IsPolynomialContractionWith.continuous_of_zero_of_bdd`, `nonvacuity_polynomialContraction_zero_of_bdd` | Proved (standard Lean axioms) |
| Corollary 2.4 (lines 287–301) | `IsPolynomialContractionWith.isPicardOperator_of_zero_of_bdd`, `IsPolynomialContractionWith.existsUnique_fixedPt_of_zero_of_bdd`, `nonvacuity_polynomialContraction_zero_of_bdd` | Proved (standard Lean axioms) |
| Corollary 2.5 (lines 306–312) | `IsConstPolynomialContractionWith.isPicardOperator`, `IsConstPolynomialContraction.isPicardOperator`, `IsConstPolynomialContraction.existsUnique_fixedPt`, `nonvacuity_constPolynomialContraction` | Proved (standard Lean axioms) |
| Remark 2.6 on Banach recovery (lines 314–319) | `isConstPolynomialContractionWith_one_iff`, `isPicardOperator_of_banach_contraction` | Proved (standard Lean axioms) |
| Example 2.7 (lines 323–389) | `fourPointPolyMap`, `isPolynomialContractionWith_fourPointPolyMap`, `isPicardOperator_fourPointPolyMap`, `not_contractingWith_fourPointPolyMap`, `not_triangle_fourPointPolyDiscrepancy` | Proved (standard Lean axioms) |
| Definition 2.8 (lines 393–402) | `IsPicardContinuous`, `isPicardContinuous_iff_dist_tendsto_zero`, `IsPicardContinuous.of_continuous`, `exists_isPicardContinuous_not_continuous_icc` | Defined & proved |
| Example 2.9 (lines 405–427) | `picardDiscontinuousIccMap`, `iterate_picardDiscontinuousIccMap_eq_of_two_le`, `isPicardContinuous_picardDiscontinuousIccMap`, `not_continuousAt_picardDiscontinuousIccMap` | Proved (standard Lean axioms) |
| Theorem 2.10 (lines 429–439) | `IsPolynomialContractionWith.isPicardOperator_of_isPicardContinuous`, `IsPolynomialContractionWith.existsUnique_fixedPt_of_isPicardContinuous`, `nonvacuity_polynomialContraction_isPicardContinuous` | Proved (standard Lean axioms) |
| Example 2.11 (lines 463–523) | `iccQuarterStepMap`, `isPolynomialContractionWith_iccQuarterStepMap`, `isPicardOperator_iccQuarterStepMap`, `not_continuous_iccQuarterStepMap` | Proved (standard Lean axioms) |
| Definition 3.1 (lines 529–535) | `IsAlmostPolynomialContractionWith`, `IsAlmostPolynomialContraction` | Defined |
| Definition 3.2 (weakly Picard operator, lines 539–545) | `IsWeaklyPicardOperator`, `isWeaklyPicardOperator_iff` | Defined |
| Theorem 3.3 (lines 549–603) | Amended forms proved (`IsAlmostPolynomialContractionWith.isWeaklyPicardOperator_repaired`, `nonvacuity_almostPolynomialContraction_repaired_subcritical`, `nonvacuity_almostPolynomialContraction_repaired_critical`); literal unmodified form shown not to hold as stated via counterexample (`not_forall_unrepaired_almostPolynomial_isWeaklyPicardOperator`, `exists_critical_boundary_counterexample_deg_two`) | Repaired & counterexamples proved (`README.md` (`## Formalization Notes`)) |
| Proposition 3.4 (lines 607–613) | `IsConstAlmostPolynomialContractionWith.isPicardContinuous`, `IsConstAlmostPolynomialContraction.isPicardContinuous` | Proved (standard Lean axioms) |
| Corollary 3.5 (lines 641–643) | `IsConstAlmostPolynomialContractionWith.isWeaklyPicardOperator`, `IsConstAlmostPolynomialContraction.isWeaklyPicardOperator`, `nonvacuity_constAlmostPolynomialContraction` | Proved (standard Lean axioms) |
| Remark 3.6 on Berinde recovery (lines 649–651) | `isConstAlmostPolynomialContractionWith_one_iff`, `isWeaklyPicardOperator_of_berinde_almost_contraction` | Proved (standard Lean axioms) |
| Example 3.7 (lines 655–692) | `threePointAlmostMap`, `isConstAlmostPolynomialContractionWith_threePointAlmostMap`, `isWeaklyPicardOperator_threePointAlmostMap`, `ncard_fixedPoints_threePointAlmostMap` | Proved (standard Lean axioms) |
| Example 3.8 (lines 696–777) | `iccQuarterAlmostStepMap`, `isAlmostPolynomialContractionWith_iccQuarterAlmostStepMap`, `isWeaklyPicardOperator_iccQuarterAlmostStepMap`, `fixedPoints_iccQuarterAlmostStepMap` | Proved (standard Lean axioms) |

---
