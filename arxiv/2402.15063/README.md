# Efficient Evaluations of Weighted Sums over the Boolean Lattice inspired by conjectures of Berti, Corsi, Maspero, and Ventura

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shalosh B. Ekhad and Doron Zeilberger, *Efficient Evaluations of Weighted Sums over the Boolean Lattice inspired by conjectures of Berti, Corsi, Maspero, and Ventura* (`arXiv:2402.15063v2`).

## Formalization Notes

The notes below record two minor typographical omissions in the general-framework displays of Shalosh B. Ekhad and Doron Zeilberger, *Efficient Evaluations of Weighted Sums over the Boolean Lattice inspired by conjectures of Berti, Corsi, Maspero, and Ventura* (`arXiv:2402.15063v2`, `main.tex`), together with concrete Lean 4 counterexamples on the paper's intended Berti–Corsi–Maspero–Ventura weights and the corresponding amended statements, as well as two display-level typographical transcriptions in `(1)`/`(1')` and `(2)`/`(2')`. None of these items affects the paper's specialized recurrences or main identities `(3)` and `(4)`.

---

### 1. Omitted Singleton Summand $f_1(p)$ in the General Recurrence for $b_p$

* **Source location:** Section "The general framework", unnumbered derivation and recurrence displays in `main.tex`, lines 227–245 (`arXiv:2402.15063v2`).
* **Discrepancy:** Given $b_p := \sum_{0 < j_1 < \dots < j_q = p} W(f_1, f_2; [j_1, \dots, j_q])$ (line 208), partitioning the subsets of $\{1, \dots, p\}$ with maximum element $p$ according to the second-largest element $j_{q-1} = p' \in \{1, \dots, p - 1\}$ accounts for all subsets of cardinality $q \ge 2$, leaving out the singleton ($q = 1$) subset $[p]$ whose weight is $W(f_1, f_2; [p]) = f_1(p)$. As written on line 240, the recurrence $b_p = \sum_{p'=1}^{p-1} f_2(p', p) \, b_{p'}$ omits the additive term $f_1(p)$ for $p \ge 2$. (When specializing to display `(5)` on line 257, the authors include this singleton contribution as the $p + \dots$ term inside the parentheses, since $-12 \frac{p(x - p)}{x^3 - x + p - p^3} \cdot p = f_1(p)$.)
* **Concrete counterexample on the paper's weights:** Specializing $(f_1, f_2)$ to the paper's multiplicative step functions (`Papers.arxiv_2402_15063.bcmvF1`, `Papers.arxiv_2402_15063.bcmvF2`, lines 191–195) at $x = 3$ and $p = 2$ (evaluating the $p' = 2$ summand of $A_3(3)$ for $3 \ge 2$), the subsets of $\{1, 2\}$ with maximum $2$ are $[2]$ (weight $f_1(2) = -8/3$) and $[1, 2]$ (weight $f_1(1) f_2(1, 2) = 2/3$), so $b_2 = -2$, whereas $\sum_{p'=1}^{1} f_2(p', 2) \, b_{p'} = 2/3 \neq -2$:
  * Witness theorem: `Papers.arxiv_2402_15063.erratum_generalSumB_bcmv_two` in `Papers/arxiv_2402_15063/FirstIdentity.lean`.
* **Amended statement:** For every integer $p \ge 1$,
  $$b_p = f_1(p) + \sum_{p'=1}^{p-1} f_2(p', p) \, b_{p'},$$
  formalized as `Papers.arxiv_2402_15063.generalSumB_rec` in `Papers/arxiv_2402_15063/MarkovianBooleanSum.lean`.

---

### 2. Additive Step-Function Arguments $(g_1, g_2)$ in the General Definition of $d_p$

* **Source location:** Section "The general framework", unnumbered display defining $d_p$ in `main.tex`, line 215 (`arXiv:2402.15063v2`).
* **Discrepancy:** Line 206 introduces $a_p, b_p, c_p, d_p$ as the general analogs of $A_p(x), B_p(x), C_p(x), D_p(x)$ built from $(f_1, f_2)$ and $(g_1, g_2)$, where $V(g_1, g_2; [j_1, \dots, j_q])$ (lines 178–186) generalizes $G(x; j_1, \dots, j_q)$. In the display on line 215, the second factor of the summand of $d_p$ is printed as $V(f_1, f_2; [j_1, \dots, j_q])$ rather than $V(g_1, g_2; [j_1, \dots, j_q])$.
* **Concrete counterexample on the paper's weights:** On the paper's step functions (`bcmvF1`, `bcmvF2`, `bcmvG1`, `bcmvG2`, lines 191–203) at $x = 2$ and $p = 1$ (the sole summand $D_1(2)$ of $C_2(2) = 2(2 + 1)^2 = 18$), $D_1(2) = f_1(1) g_1(1) = (-2)(-9) = 18$, whereas substituting $(f_1, f_2)$ into $V$ gives $W(f_1, f_2; [1]) \, V(f_1, f_2; [1]) = (-2)(-2) = 4 \neq 18$:
  * Witness theorem: `Papers.arxiv_2402_15063.erratum_generalSumD_bcmv_one` in `Papers/arxiv_2402_15063/SecondIdentity.lean`.
* **Amended statement:** Defining $d_p := \sum_{0 < j_1 < \dots < j_q = p} W(f_1, f_2; [j_1, \dots, j_q]) \, V(g_1, g_2; [j_1, \dots, j_q])$ (`Papers.arxiv_2402_15063.generalSumD` in `Papers/arxiv_2402_15063/MarkovianBooleanSum.lean`) recovers $D_p(x)$ under specialization (`Papers.arxiv_2402_15063.bcmvSumD_eq_generalSumD` in `Papers/arxiv_2402_15063/SecondIdentity.lean`) and satisfies the quadratic-time dynamic-programming recurrence `Papers.arxiv_2402_15063.generalSumD_rec`.

---

### Notational Transcriptions in Displays `(1)`, `(1')`, `(2)`, `(2')` and Postscript Closed Forms

* In displays `(1)` and `(1')` (`main.tex`, lines 60 and 107), the first denominator factor is printed with a stray typographical $j$ as $p^3 - p j + j_1 - j_1^3$ (respectively $x^3 - x j + j_1 - j_1^3$), where the uniform factor is $p^3 - p + j_i - j_i^3$ (respectively $x^3 - x + j_i - j_i^3$). `Papers/arxiv_2402_15063/Weights.lean` transcribes the intended uniform product $\prod_{i=1}^q (x^3 - x + j_i - j_i^3)$, matching $f_1, f_2$ in `main.tex`.
* In displays `(2)` and `(2')` (`main.tex`, lines 68–73 and 113–118), the line break before $\frac{38}{15}(j_1^2 + \dots + j_q^2)$ omits the leading $+$ sign. `Papers/arxiv_2402_15063/Weights.lean` transcribes the intended sum, matching $g_1, g_2$ in `main.tex`.
* In `Papers/arxiv_2402_15063/HolonomicClosedForm.lean`, the explicit polynomial numerators `Papers.arxiv_2402_15063.closedFormDPoly` and `Papers.arxiv_2402_15063.closedFormCPoly` make explicit Mark van Hoeij's rational-plus-harmonic solution announced in the postscript of `arXiv:2402.15063v2` (`main.tex`, lines 313–324).

## Source & Attribution

* **Title:** Efficient Evaluations of Weighted Sums over the Boolean Lattice inspired by conjectures of Berti, Corsi, Maspero, and Ventura
* **Authors:** Shalosh B. Ekhad and Doron Zeilberger
* **Copyright:** Copyright © 2024 Shalosh B. Ekhad and Doron Zeilberger (retained under the source license)
* **Source:** https://arxiv.org/abs/2402.15063v2 (`arXiv:2402.15063v2`, dated February 28, 2024; LaTeX source `main.tex`)
* **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties:** The original preprint is licensed and provided "as-is" without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice:** The Lean 4 modules (`Papers/arxiv_2402_15063.lean` and `Papers/arxiv_2402_15063/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the mathematical definitions, recurrences, and theorems of `arXiv:2402.15063v2`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope

Every mathematical definition, dynamic-programming recurrence, closed-form evaluation, homogeneous second-order linear recurrence over $\mathbb{Q}(X)$, and both Boolean-lattice identities `(3)` and `(4)` of Berti, Corsi, Maspero, and Ventura (including Mark van Hoeij's explicit closed-form proof of `(4)` announced in the postscript of `arXiv:2402.15063v2`) are formalized unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) over `Mathlib`, with zero external axioms or conditional hypotheses:

1. **First Berti–Corsi–Maspero–Ventura Identity (Display `(3)`):** For every integer $p \ge 2$ and any characteristic-zero field $K$,
   $$\sum_{q=1}^{p-1} \sum_{0 < j_1 < \dots < j_q < p} n_q^{(p)}(j_1, \dots, j_q) = -p$$
   (`Papers.arxiv_2402_15063.bcmv_first_identity`, `Papers.arxiv_2402_15063.bcmv_first_identity_subsets`).
2. **Second Berti–Corsi–Maspero–Ventura Identity (Display `(4)` and Postscript):** For every integer $p \ge 2$ and any characteristic-zero field $K$,
   $$\sum_{q=1}^{p-1} \sum_{0 < j_1 < \dots < j_q < p} n_q^{(p)}(j_1, \dots, j_q) \, g_q^{(p)}(j_1, \dots, j_q) = p(p + 1)^2$$
   (`Papers.arxiv_2402_15063.bcmv_second_identity`, `Papers.arxiv_2402_15063.bcmv_second_identity_subsets`).
3. **Formal-Variable Decoupling, Closed Forms, and Second-Order Holonomic Recurrences:** For the decoupled sums $A_p(x), B_p(x), C_p(x), D_p(x)$ both over arbitrary characteristic-zero fields (away from the cubic poles $x^3 - x + k - k^3 = 0$) and unconditionally at the formal indeterminate `RatFunc.X : RatFunc ℚ`, the formalization establishes the rational closed forms of $B_p(x)$ and $A_p(x)$, Mark van Hoeij's rational-plus-harmonic closed forms of $D_p(x)$ and $C_p(x)$ in terms of $\sum_{k=1}^{p-1} \frac{k}{x^3 - x + k - k^3}$, and explicit homogeneous second-order linear recurrences for $D_p(\mathrm{X})$ and $C_p(\mathrm{X})$ over `RatFunc ℚ` with non-vanishing leading and trailing coefficients.

## Section-to-Module Mapping

| Paper section / displays (`main.tex`, `arXiv:2402.15063v2`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| "An Intriguing Email message from Alberto Maspero" — Displays `(1)` and `(2)` (lines 53–79); "Why are such sums interesting?" — Displays `(1')` and `(2')` and specialization at $x = p$ (lines 97–124); step functions $f_1, f_2, g_1, g_2$ (lines 188–204) | `Papers/arxiv_2402_15063/Weights.lean` | `cubicDenom`, `quadDenom`, `cubicDenom_natCast_ne_zero`, `cubicDenom_ratFuncX_ne_zero`, `bcmvWeightN`, `bcmvWeightG`, `decoupledWeightNTuple`, `decoupledWeightGTuple`, `decoupledWeightN`, `decoupledWeightG`, `bcmvF1`, `bcmvF2`, `bcmvG1`, `bcmvG2`, `decoupledWeightN_singleton`, `decoupledWeightN_concat`, `decoupledWeightG_singleton`, `decoupledWeightG_concat` |
| "The general framework" — Markovian weights $W(f_1, f_2; \cdot)$ and $V(g_1, g_2; \cdot)$, subset-to-tuple bijections, sequences $b_p, a_p, d_p, c_p$, and quadratic-time dynamic-programming recurrences (lines 160–250) | `Papers/arxiv_2402_15063/MarkovianBooleanSum.lean` | `markovMulList`, `markovAddList`, `markovMulSet`, `markovAddSet`, `nonemptySubsetsIoo`, `subsetsWithMax`, `strictTuplesIoo`, `strictTuplesMaxEq`, `sum_nonemptySubsetsIoo_eq_sum_strictTuplesIoo`, `sum_subsetsWithMax_eq_sum_strictTuplesMaxEq`, `generalSumB`, `generalSumA`, `generalSumD`, `generalSumC`, `generalSumB_rec`, `generalSumD_rec`, `sum_Icc_pow_one` .. `sum_Icc_pow_five` |
| Displays `(3)`, `(3')`, `(3'')`, decomposition $A_p(x) = \sum_{p'=1}^{p-1} B_{p'}(x)$, recurrence `(5)`, rational closed forms for $B_p(x)$ and $A_p(x)$, and proof of $A_p(p) = -p$ (lines 80–84, 125–155, 252–280) | `Papers/arxiv_2402_15063/FirstIdentity.lean` | `decoupledWeightN_sort_eq_markovMulSet`, `decoupledWeightG_sort_eq_markovAddSet`, `bcmvSumA`, `bcmvSumB`, `bcmvSumA_eq_sum_bcmvSumB`, `bcmvSumB_rec`, `bcmvSumB_eq`, `bcmvSumB_ratFuncX`, `bcmvSumA_eq`, `bcmvSumA_ratFuncX`, `bcmvSumA_natCast`, `bcmv_first_identity`, `bcmv_first_identity_subsets` |
| Closed-form harmonic evaluations of $D_p(x)$ and $C_p(x)$ and homogeneous second-order linear recurrences over `RatFunc ℚ` (lines 281–297, 313–324) | `Papers/arxiv_2402_15063/HolonomicClosedForm.lean` | `harmonicCubicSum`, `closedFormB`, `closedFormDPoly`, `closedFormD`, `closedFormCPoly`, `closedFormC`, `closedFormD_step`, `closedFormC_succ_sub`, `sum_closedFormD_eq_closedFormC`, `closedFormC_natCast`, `closedFormD_second_order_recurrence`, `closedFormC_second_order_recurrence` |
| Displays `(4)`, `(4')`, `(4'')`, decomposition $C_p(x) = \sum_{p'=1}^{p-1} D_{p'}(x)$, recurrence for $D_p(x)$, closed-form & holonomic transfers, and proof of $C_p(p) = p(p + 1)^2$ (lines 85–90, 132–158, 281–324) | `Papers/arxiv_2402_15063/SecondIdentity.lean` | `bcmvSumC`, `bcmvSumD`, `bcmvSumC_eq_sum_bcmvSumD`, `bcmvSumD_rec`, `bcmvSumD_eq_closedFormD`, `bcmvSumD_ratFuncX`, `bcmvSumC_eq_closedFormC_of_two_le`, `bcmvSumC_ratFuncX`, `bcmvSumD_second_order_recurrence`, `bcmvSumC_second_order_recurrence`, `bcmvSumC_natCast`, `bcmv_second_identity`, `bcmv_second_identity_subsets` |
