# Markoff $m$-Triples with $k$-Fibonacci Components (`arXiv:2409.13885v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Three minor statement/intermediate-bound discrepancies appear in the compiled text of `arXiv:2409.13885v1` (`main.tex`). None affects the main classification theorems (`\label{th1}` and `\label{th2}`), which hold exactly as stated.

### 1. Typographical subscript in $L_3$ (`main.tex`, line 510, Lemma `\ref{lemma:KaramataBound}`)

* **Source statement (`arXiv:2409.13885v1`, line 510)**: Defines
  $$L_3 = \left(1 - \frac{3}{D_3}\right)(1 + 2\alpha_3^{-2}) - \left(6 + \frac{12}{D_k}\right)\alpha_2^{-4}.$$
* **Note**: The final factor is printed with $\alpha_2^{-4}$ (and $D_k$) rather than $\alpha_3^{-4}$ (and $D_3$). With $\alpha_2^{-4} \approx 0.0294$, the printed expression evaluates to $\approx -0.0759 < \alpha_3^{-2} \approx 0.0917$, violating Lemma `\ref{lemma:Lkinequality}` ($L_3 > \alpha_3^{-2}$). Line 570 of the paper's proof evaluates $1 - 3/D_3 + p_3(\alpha_3^{-2})$ using $\alpha_3^{-4}$, which gives $L_3 \approx 0.1203 > \alpha_3^{-2}$.
* **Counterexample & repair (`Papers/arxiv_2409_13885/MinimalUniqueness.lean`)**: `erratum_constLThreePrinted_lt_inv_alpha_sq` proves `constLThreePrinted < (binetAlpha 3) ^ (-2 : ℤ)`. Defining `constL 3` with $\alpha_3^{-4}$ (`Defs.lean`) restores both `karamata_bound_ge_three` and `constL_gt_inv_alpha_sq` (`MinimalBounds.lean`).

### 2. Sporadic exception $(k, a, b, c) = (2, 2, 2, 4)$ in the lower bound of Lemma `\ref{lemma:increasing}` (`main.tex`, line 599)

* **Source statement (`arXiv:2409.13885v1`, line 599)**: States that for any ordered minimal Markoff-Fibonacci $m$-triple $(F_k(a), F_k(b), F_k(c))$ with $c \ge 3$,
  $$m_k(1, 1, c) \ge m_k(a, b, c) \ge m_k(a, c - a - s, c),$$
  where $s = 1$ for $k = 2$ and $s = 0$ for $k \ge 3$.
* **Note**: Lemma `\ref{lemma:F(n+m)<=3F(n)F(m)}` (`\eqref{case_2}`) shows that for $k = 2$, minimality $F_2(c) \ge 3 F_2(a) F_2(b)$ holds either when $c \ge a + b + 1$ (so $b \le c - a - 1$) or at the single sporadic triple $(a, b, c) = (2, 2, 4)$, where $(F_2(2), F_2(2), F_2(4)) = (2, 2, 12)$ is minimal ($12 \ge 3 \cdot 2 \cdot 2$), $c = 4 \ge 3$, yet $c - a - 1 = 1 < 2 = b$ and $m_2(2, 2, 4) = 8 < 77 = m_2(2, 1, 4)$.
* **Counterexample & repair (`Papers/arxiv_2409_13885/MinimalUniqueness.lean`)**: `erratum_minimal_bound_counterexample` verifies that $(F_2(2), F_2(2), F_2(4))$ is an ordered minimal Markoff $8$-triple while $m_2(2, 2, 4) < m_2(2, 4 - 2 - 1, 4)$. `markoffIndex_minimal_bounds` (`MinimalBounds.lean`) adds the guard `(k, a, b, c) ≠ (2, 2, 2, 4)`, and `third_index_eq_of_same_markoffIndex` (`MinimalUniqueness.lean`) handles $(k, a, b, c) = (2, 2, 2, 4)$ directly ($m = 8$, ruling out $c' = 3$ where $m_2(1, 1, 3) = 12$).

### 3. Intermediate inequality $3 F_3(2b - 2) \le \frac{3}{4} F_3(b)^2$ at $b = 4$ (`main.tex`, line 766, proof of Theorem `\ref{th2}`)

* **Source statement (`arXiv:2409.13885v1`, line 766)**: In the case $k = 3$, $c = a + b$, $b' \le b - 2$ of Theorem `\ref{th2}`, the proof states
  $$3 F_3(a + b) F_3(b' - a) F_3(b - b') \le 3 F_3(2b - 2) \le \frac{3}{4} F_3(b)^2.$$
* **Note**: While $4 F_k(2b - 2) \le F_k(b)^2$ holds for all $k \ge 4$ (Lemma `\ref{lemma:F(2b-2)lesssquares}`), for $k = 3$ and $b = 4$ (which arises, for instance, when $a = 1, b = 4, a' = 3, b' = 2$, where $b' \le b - 2$), we have $F_3(4) = 33$ and $F_3(6) = 360$, so $3 F_3(6) = 1080 > 816.75 = \frac{3}{4} F_3(4)^2$ (equivalently, $4 \cdot 3 F_3(6) = 4320 > 3267 = 3 F_3(4)^2$).
* **Counterexample & repair (`Papers/arxiv_2409_13885/MinimalUniqueness.lean`)**: `erratum_kThree_b_four_counterexample` proves `3 * kFib 3 4 ^ 2 < 4 * (3 * kFib 3 (2 * 4 - 2))`. The formalization repairs the case $k = 3, c = a + b, b' \le b - 2$ (`minimal_distinct_ordered_pair_classification`) using $b' - a \ge 2$ and $b - b' \ge 2$, which yield $17 F_3(b' - a) F_3(b - b') \le 16 F_3(b - a - 1)$ (`seventeen_mul_kFib_three_prod_le`) and $3 F_3(2b - 2) \le F_3(b)^2$ (`three_mul_kFib_three_two_mul_sub_two_le_sq`), giving $3 F_3(a + b) F_3(b' - a) F_3(b - b') \le \frac{16}{17} F_3(b)^2$ and $F_3(a')^2 + F_3(b')^2 \le \frac{2}{81} F_3(b)^2$, whose sum is $\frac{1330}{1377} F_3(b)^2 < F_3(b)^2$.

## Source & Attribution

- **Title**: Markoff $m$-triples with $k$-Fibonacci components
- **Authors**: D. Alfaya, L. A. Calvo, A. Martínez de Guinea, J. Rodrigo, A. Srinivasan
- **Source**: <https://arxiv.org/abs/2409.13885> (`arXiv:2409.13885v1`, submitted 2024-09-20)
- **Copyright**: Copyright © 2024 the author(s), retained under the Creative Commons Attribution 4.0 International license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The original paper is distributed under CC BY 4.0 without representations or warranties of any kind (Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: The Lean 4 formalization in `Papers/arxiv_2409_13885.lean`, `Papers/arxiv_2409_13885/*.lean`, and `Papers/arxiv_2409_13885/README.md` is an AI-generated adaptation translating the mathematical definitions, lemmas, theorems, and proofs of `arXiv:2409.13885v1` into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, preliminary identities, classification theorems, and proof arguments of `arXiv:2409.13885v1` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Non-minimal classification (Theorem 1.1 / Section 3)**: For $k \ge 2$ and $m > 0$, every ordered non-minimal Markoff $m$-triple with $k$-Fibonacci components ($0 < x_0 \le x_1 \le x_2 < 3 x_0 x_1$ and $x_0^2 + x_1^2 + x_2^2 = 3 x_0 x_1 x_2 + m$) has $k = 2$, $m = 8$, and $(x_0, x_1, x_2) = (F_2(2), F_2(2n), F_2(2n + 2))$ for some integer $n \ge 2$, forming an infinite Vieta-linked branch on the Markoff $8$-tree.
2. **Minimal uniqueness & $k = 3$ parity family (Theorem 1.2 / Theorem 4.8)**: For $k \ge 2$ and $m > 0$, any minimal Markoff $m$-triple with $k$-Fibonacci components ($x_2 \ge 3 x_0 x_1$) is uniquely determined by $m$, except when $k = 3$ and $m = m_3(a, b, a+b)$ with $a \ge 1$ odd, $b$ even, and $b \ge a + 3$, which admits the exact pair of distinct ordered minimal Markoff $m$-triples $(F_3(a), F_3(b), F_3(a+b))$ and $(F_3(a+1), F_3(b-1), F_3(a+b))$.

Three minor typographical/bound discrepancies in `arXiv:2409.13885v1` (lines 510, 599, and 766 of `main.tex`) are documented with executable Lean counterexamples and adjusted formulations in `## Formalization Notes`.

## Canonical Carriers & Upstream Reuse

* `TauCeti.NumberTheory.Markoff.Basic`: `TauCeti.markoffForm` and `TauCeti.markoffVieta` are used directly to define `markoffIndex`, `IsOrderedMarkoffTriple`, and the Vieta mutation step on the Markoff $8$-tree (`pell_branch_vieta_step`).
* `PaperLib.Algebra.LinearRecurrence.Lucas`: `LinearRecurrence.lucasU` and `LinearRecurrence.sub_mul_lucasU_eq_sub_pow` establish Binet's formula (`binetDisc_mul_kFib`, `binet_formula`).
* `PaperLib.NumberTheory.FibonacciPolynomial.Basic` & `PaperLib.NumberTheory.FibonacciPolynomial.Lucas`: `Polynomial.fibonacciPoly` and `Nat.pell` connect `kFib k n` to Fibonacci polynomials (`kFib_eq_eval_fibonacciPoly`) and Pell numbers (`kFib_two_eq_pell`).

## Module Map

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1–2 (`\eqref{Markoffeq}`, `\eqref{Minimals}`, `\eqref{df:k_fibonacci}`, `\eqref{eq:Binet}`) | `Papers/arxiv_2409_13885/Defs.lean` | `kFib`, `binetDisc`, `binetAlpha`, `binetBeta`, `binet_formula`, `markoffIndex`, `IsOrderedMarkoffTriple`, `IsMinimalMarkoffTriple`, `IsNonMinimalMarkoffTriple`, `HasKFibComponents`, `constL` |
| Section 2 | `Papers/arxiv_2409_13885/Preliminary.lean` | `vajda_identity`, `kFib_add`, `k_mul_kFib_le_succ`, `kFib_mul_le_add_sub_one`, `k_sq_mul_kFib_add_sub_one_le`, `dOcagne_identity`, `catalan_identity`, `simson_identity`, `k_mul_sum_range_kFib_sq`, `four_mul_kFib_two_mul_sub_two_le_sq`, `pell_ge_three_mul_iff`, `kFib_ge_three_mul_iff`, `kFib_eq_three_mul_iff` |
| Section 3 (`\label{lemma:m_negativo}`, `\eqref{eq:2-non-minimal}`, Figure `\ref{8-markovtree}`) | `Papers/arxiv_2409_13885/NonMinimal.lean` | `markoffIndex_nonpos_of_lt_add`, `markoffIndex_two_nonpos_of_le_add`, `markoffIndex_two_one_succ_nonpos`, `markoffIndex_two_one_succ_eq_zero_iff`, `markoffIndex_two_two_succ_neg`, `markoffIndex_two_two_add_two`, `pell_branch_isOrderedMarkoffTriple`, `pell_branch_isNonMinimalMarkoffTriple`, `pell_branch_vieta_step`, `nonMinimal_kFib_markoffTriple_classification` |
| Section 4 | `Papers/arxiv_2409_13885/MinimalBounds.lean` | `karamata_bound_two`, `karamata_bound_ge_three`, `constL_gt_inv_alpha_sq`, `markoffIndex_anti`, `markoffIndex_eq_iff_of_le`, `markoffIndex_minimal_bounds` |
| Section 4 | `Papers/arxiv_2409_13885/MinimalUniqueness.lean` | `third_index_eq_of_same_markoffIndex`, `index_order_of_distinct_same_third`, `sum_indices_eq_of_same_third`, `markoffIndex_three_parity_symmetry`, `minimal_kFib_markoffTriple_uniqueness` |
| Root export | `Papers/arxiv_2409_13885.lean` | Re-exports all five modules above |
