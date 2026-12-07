# On a Combinatorial Problem Arising in Machine Teaching (`arXiv:2402.04907`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On a Combinatorial Problem Arising in Machine Teaching* (`arXiv:2402.04907`).

## Formalization Notes

The notes below record the mathematical discrepancies encountered when formalizing the compiled text of *On a Combinatorial Problem Arising in Machine Teaching* (`arXiv:2402.04907v2`, `main.tex`).

### 1. Lemma 4.5 (Section 4): Counterexample for General `t ≥ 1`

#### Note

Lemma 4.5 in `main.tex` (lines 524–527) states:

> Let $s, r, t$ be non-negative integers such that $r, t \ge 1$ and $s \ge r + t - 1$. Denote by $T = [s, s + r - 1]$ and $B = [s - r - t + 1, s - t]$. Then there exists a bijective mapping $\theta : T \to B$ such that $|\theta(x)| \ge |x| - |t|$ for all $x \in T$.

This statement does not hold in full generality for arbitrary $t \ge 1$. At $(s, r, t) = (5, 2, 4)$:
- All stated hypotheses are satisfied: $r = 2 \ge 1$, $t = 4 \ge 1$, and $s = 5 \ge 2 + 4 - 1 = 5$.
- $T = [5, 6] = \{5, 6\}$, with Hamming weights $|5| = 2$, $|6| = 2$, and $|t| = |4| = 1$, so $|x| - |t| = 1$ for every $x \in T$.
- $B = [0, 1] = \{0, 1\}$, with $|0| = 0$ and $|1| = 1$.
- Under any bijection $\theta : \{5, 6\} \to \{0, 1\}$, whichever element $x \in \{5, 6\}$ satisfies $\theta(x) = 0$ violates $|\theta(x)| \ge |x| - |t|$, since $0 < 1$.

In the proof of Lemma 4.5 (`main.tex` lines 550–561), the case split assumes that when the leftmost `1` first appears in the $M_T$ block, that bottom row of $T_1$ equals $100\dots0$ (a power of two $2^m$) so that deleting the first column of $T_1$ yields $\{0, 1, \dots, |T_1| - 1\}$. When a power of two $2^m$ lies strictly in the gap $s - t < 2^m < s$ (for example $s - t = 1 < 4 < 5 = s$), all rows of $M_B$ begin with `0` and all rows of $M_T$ begin with `1`, yet the bottom row of $M_T$ is $s > 2^m$, not $2^m$.

#### Counterexample and Formalization

- **Counterexample**: `Papers.arxiv_2402_04907.not_hammingWeight_shift_bijection_general` (and `not_forall_hammingWeight_shift_bijection`) in [`Papers/arxiv_2402_04907/Section4Bijection.lean`](Papers/arxiv_2402_04907/Section4Bijection.lean), proving that no bijection `Finset.Icc 5 6 ≃ Finset.Icc 0 1` satisfies the bound for $(s, r, t) = (5, 2, 4)$.
- **Formalized statement**: `Papers.arxiv_2402_04907.hammingWeight_shift_bijection_of_le_two` (with specializations `hammingWeight_shift_bijection_one` and `hammingWeight_shift_bijection_two`) in [`Papers/arxiv_2402_04907/Section4Bijection.lean`](Papers/arxiv_2402_04907/Section4Bijection.lean), restricting $t$ to $t \in \{1, 2\}$. When $t = 1$, the intervals $B$ and $T$ are adjacent so no gap exists; when $t = 2$, the gap contains only $s - 1 = 2^m$ (so $s = 2^m + 1$ and $r < 2^m$ when $s + r - 1 < 2^{m+1}$), which is resolved by applying Graham's lemma (Lemma 4.3) to the complement interval $[2^m - 1 - r, 2^m - 2]$. Since Lemma 4.7 (`main.tex` lines 616–617) only invokes Lemma 4.5 at $t = 1$ and $t = 2$, the remainder of the proof of Theorems 3.1 and 2.1 goes through without loss.

### 2. Theorem 3.1 and Lemma 3.3 (Section 3): Empty Minimization Range at `k = 1`

#### Note

Both Theorem 3.1 (`main.tex` lines 311–315) and Lemma 3.3 (`main.tex` lines 343–346) quantify over all positive integers $q, n, k$ with $q \le n$ and $k \le 2^n$:
- Theorem 3.1 asserts:
  $$\min_{\lceil k/2 \rceil \le x \le k - 1} \bigl(h_q(n, x) + h_{q-1}(n - 1, k - x)\bigr) = h_q(n, \lceil k/2 \rceil) + h_{q-1}(n - 1, \lfloor k/2 \rfloor).$$
- Lemma 3.3 asserts:
  $$m_q(n, k) \ge \min_{\lceil k/2 \rceil \le x \le k - 1} \bigl(m_q(n, x) + m_{q-1}(n - 1, k - x)\bigr).$$

When $k = 1$, $\lceil k/2 \rceil = 1$ and $k - 1 = 0$, so the index interval $[\lceil k/2 \rceil, k - 1] = [1, 0]$ is empty. Consequently, in `WithTop ℕ` (where the empty minimum is $\top = +\infty$), at $(q, n, k) = (1, 1, 1)$ the left-hand side of Theorem 3.1 is $\top \ne 1 = \binom{1}{1} + 0$ and the right-hand side of Lemma 3.3 is $\top > 1 = m_1(1, 1)$. (Notice that the proof of Lemma 3.3 on line 351 handles $k = 1$ separately via $m_q(A) = \binom{n}{q}$ and then assumes $k > 1$ on line 353, and Lemma 3.4 on line 408 applies Theorem 3.1 and Lemma 3.3 only for $k > 1$.)

#### Lean Counterexamples and Repair

- **Counterexamples**: `Papers.arxiv_2402_04907.conjecture_A_empty_range_at_one` and `Papers.arxiv_2402_04907.m_recurrence_empty_range_at_one` in [`Papers/arxiv_2402_04907/Section4Main.lean`](Papers/arxiv_2402_04907/Section4Main.lean).
- **Amended statements**: `Papers.arxiv_2402_04907.conjecture_A` (and `conjecture_A_pointwise`) in [`Papers/arxiv_2402_04907/Section4Main.lean`](Papers/arxiv_2402_04907/Section4Main.lean) and `Papers.arxiv_2402_04907.minProjUniqueRowSum_ge_min_add` (and `minProjUniqueRowSum_ge_exists_add`) in [`Papers/arxiv_2402_04907/Section3.lean`](Papers/arxiv_2402_04907/Section3.lean), adding the missing hypothesis $2 \le k$ so that `Finset.Icc ((k + 1) / 2) (k - 1)` is nonempty. Theorem 2.1 (`Papers.arxiv_2402_04907.main_theorem`) still holds for all $1 \le k \le 2^n$, with $k = 1$ proved directly from $m_q(n, 1) = \binom{n}{q} = h_q(n, 1)$.

## Source & Attribution

- **Title**: *On a Combinatorial Problem Arising in Machine Teaching*
- **Author(s)**: Brigt Håvardstun, Jan Kratochvíl, Joakim Sunde, Jan Arne Telle
- **Copyright**: Copyright © 2024 Brigt Håvardstun, Jan Kratochvíl, Joakim Sunde, Jan Arne Telle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.04907 (`arXiv:2402.04907v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, observations, lemmas, corollaries, and main theorems of `main.tex` are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Two statement discrepancies discovered during formalization are documented with compiling counterexamples and amended statements in `## Formalization Notes`:
1. **Theorem 3.1 and Lemma 3.3** are formalized with the missing lower bound $k \ge 2$, because at $k = 1$ the minimization interval $[\lceil k/2 \rceil, k - 1] = [1, 0]$ is empty; Lemma 3.4 only uses $k \ge 2$ in its inductive step.
2. **Lemma 4.5** is false for general $t \ge 1$ (smallest counterexample $(s, r, t) = (5, 2, 4)$), and is formalized for $t \in \{1, 2\}$, which is the exact scope needed by Lemma 4.7.

## Module Map

| Module | Paper Section | Key Declarations (`Papers.arxiv_2402_04907`) |
|:--- |:--- |:--- |
| [`Papers/arxiv_2402_04907/Basic.lean`](Papers/arxiv_2402_04907/Basic.lean) | Section 2 | `distinctRowMatrices`, `uniqueRowCount`, `colSubmatrix`, `projUniqueRowSum`, `minProjUniqueRowSum`, `canonicalMatrix`, `canonicalProjSum`, `bigBinVec`, `intChoose`, `range_canonicalMatrix_eq_image_bigBinVec`, `canonicalMatrix_mem_distinctRowMatrices` |
| [`Papers/arxiv_2402_04907/Section3.lean`](Papers/arxiv_2402_04907/Section3.lean) | Section 3 | `canonicalProjSum_recurrence` (Lemma 3.2), `minProjUniqueRowSum_ge_exists_add`, `minProjUniqueRowSum_ge_min_add` (Lemma 3.3, $k \ge 2$), `main_of_sufficient_condition` (Lemma 3.4) |
| [`Papers/arxiv_2402_04907/Section4Binomial.lean`](Papers/arxiv_2402_04907/Section4Binomial.lean) | Section 4 | `canonicalProjSum_succ_rows`, `canonicalProjSum_pred_rows` (Lemma 4.1), `canonicalProjSum_add_rows`, `canonicalProjSum_sub_rows`, `canonicalProjSum_sub_sub_one_rows` (Corollary 4.2), `popcount_sub_ge_sub` (Observation 4.4), `choose_sub_le_choose`, `intChoose_sub_one_le_of_sub_one_le` (Observation 4.6) |
| [`Papers/arxiv_2402_04907/Section4Bijection.lean`](Papers/arxiv_2402_04907/Section4Bijection.lean) | Section 4 | `graham_bijection`, `graham_bijection_Ico` (Lemma 4.3), `hammingWeight_shift_bijection_of_le_two` (amended Lemma 4.5, $t \in \{1, 2\}$), `not_hammingWeight_shift_bijection_general` (counterexample at $(5, 2, 4)$) |
| [`Papers/arxiv_2402_04907/Section4Main.lean`](Papers/arxiv_2402_04907/Section4Main.lean) | Sections 2–4 | `sum_intChoose_ge_sum_pred`, `sum_intChoose_ge_sum_pred_sub_one` (Lemma 4.7), `conjecture_A` (Theorem 3.1, $k \ge 2$), `main_theorem` (Theorem 2.1), `main_theorem_two_three_five`, `conjecture_A_empty_range_at_one`, `m_recurrence_empty_range_at_one` |
| [`Papers/arxiv_2402_04907.lean`](Papers/arxiv_2402_04907/) | Umbrella | Re-exports all modules of the formalization |
