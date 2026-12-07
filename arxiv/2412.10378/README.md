# Expansions of Real Numbers in Non-Integer Bases and Characterisation of Lazy Expansion of 1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Vorashil Farzaliyev, *Expansions of real numbers in non-integer bases
and charaterisation of Lazy expansion of 1* (`arXiv:2412.10378v1`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer to the compiled LaTeX source (`main.tex`) of
Vorashil Farzaliyev, *Expansions of real numbers in non-integer bases and charaterisation of Lazy
expansion of 1* (`arXiv:2412.10378v1`), and are accompanied by compiling Lean 4 counterexamples on
`ℝ` and `ℕ → Fin 2` under standard Lean axioms.

1. **Chapter 5, Theorem 5.1(b) `[Theorem 1(b)]` (`main.tex`, lines 1028–1031 and 1043)**
   - **Note**: Part (b) states that an expansion $(a_i)_{i \ge 1}$ of $1$ is unique if and
     only if $(1 - a_{k+i})_{i \ge 1} \stackrel{L}{<} (a_i)_{i \ge 1}$ whenever $a_k = 1$. In
     the $(\Leftarrow)$ proof (line 1043), the source cites Lemma 5.4(b) `[Lemma 10.4(b)]`,
     which establishes that $(a_i)_{i \ge 1}$ is the *lazy* expansion of $1$, not that it is also
     the *greedy* expansion.
   - **Counterexample (`theorem5_1_b_counterexample` in `GreedyCharacterisation.lean`)**: Let
     $\beta \in (1, 2)$ be the Tribonacci constant solving $\beta^3 = \beta^2 + \beta + 1$
     ($\beta \approx 1.83929$), and let $a = (1, 1, 0)^\infty$ (0-indexed `a n = 1` for
     `n % 3 ∈ {0, 1}` and `0` otherwise). Then $\sum_{i \ge 1} a_i \beta^{-i} = 1$, and for every
     $k$ with $a_k = 1$ the complemented tail $(1 - a_{k+i})_{i \ge 1}$ begins either
     $(0, 1, \dots)$ or $(1, 0, 0, \dots)$, both lexicographically smaller than
     $a = (1, 1, 0, \dots)$. However, $(1, 1, 1, 0, 0, 0, \dots)$ is also a $\beta$-expansion of
     $1$, so $a$ is not unique.
   - **Sharp amended statement (`theorem5_1_b` in `GreedyCharacterisation.lean`)**: An expansion
     $(a_i)_{i \ge 1}$ of $1$ is unique if and only if both
     $(a_{m+i})_{i \ge 1} \stackrel{L}{<} (a_i)_{i \ge 1}$ whenever $a_m = 0$ and
     $(1 - a_{k+i})_{i \ge 1} \stackrel{L}{<} (a_i)_{i \ge 1}$ whenever $a_k = 1$.

2. **Chapter 6, Theorem 6.1(b)–(c) `[Theorem 2(b)–(c)]` (`main.tex`, lines 1196–1198)**
   - **Note**: When summarizing Lemmas 6.1 and 6.2 in Theorem 2, the base intervals
     $(1, \frac{1+\sqrt{5}}{2}]$ and $(\frac{1+\sqrt{5}}{2}, 2)$ are transposed between parts (b)
     and (c):
     - Part (b) assumes $\beta \in (1, \frac{1+\sqrt{5}}{2}]$ (whereas Lemma 6.1 assumes
       $\beta \in (\frac{1+\sqrt{5}}{2}, 2)$).
     - Part (c) assumes $\beta \in (\frac{1+\sqrt{5}}{2}, 2)$ (whereas Lemma 6.2 assumes
       $\beta \in (1, \frac{1+\sqrt{5}}{2}]$).
   - **Counterexamples (`theorem6_1_b_counterexample` and `theorem6_1_c_counterexample` in `LazyCharacterisation.lean`)**:
     - For part (b), take $\beta = \frac{3}{2} \in (1, \frac{1+\sqrt{5}}{2}]$. The lazy expansion
       of $1$ begins $(a_1, a_2, a_3, \dots) = (0, 1, 0, \dots)$, so at $k = 2$ ($a_2 = 1$), the
       complemented tail $(1 - a_{2+i})_{i \ge 1}$ begins with $1 - a_3 = 1 > 0 = a_1$, giving
       $(1 - a_{2+i})_{i \ge 1} \stackrel{L}{>} (a_i)_{i \ge 1}$.
     - For part (c), take $\beta = \frac{9}{5} \in (\frac{1+\sqrt{5}}{2}, 2)$. The lazy expansion
       of $1$ begins $(a_1, a_2, a_3, a_4, a_5, \dots) = (1, 1, 0, 1, 0, \dots)$, so at $k = 3$
       ($a_3 = 0$), the shifted tail $(a_{3+i})_{i \ge 1}$ begins $(1, 0, \dots) \stackrel{L}{<} (1, 1, \dots)$.
   - **Sharp amended statements (`theorem6_1_b` and `theorem6_1_c` in `LazyCharacterisation.lean`)**:
     Restoring $\beta \in (\frac{1+\sqrt{5}}{2}, 2)$ in part (b) (with the leading-index conclusion
     noted in Item 4 below) and $\beta \in (1, \frac{1+\sqrt{5}}{2}]$ in part (c) aligns Theorem 2
     with Lemmas 6.1 and 6.2.

3. **Chapter 6, Lemma 6.1 (`main.tex`, lines 1049–1051 and 1158) — Domain restriction $x = 1$ in $(\Leftarrow)$**
   - **Note**: Lemma 6.1 is stated as an equivalence for all $x = \sum_{i \ge 1} a_i \beta^{-i} \ge 1$
     and $\beta \in (\frac{1+\sqrt{5}}{2}, 2)$. In the $(\Leftarrow)$ proof (line 1158), the
     source specializes to $x = 1 \le 1$ in order to invoke Lemma 5.4(b), which is the case
     needed for Theorem 2. For $x > 1$, the $(\Leftarrow)$ implication does not hold.
   - **Counterexample (`lemma6_1_gt_one_counterexample` in `LazyCharacterisation.lean`)**: Take
     $\beta = \frac{81}{50} = 1.62 \in (\frac{1+\sqrt{5}}{2}, 2)$ and the period-$6$ sequence
     $a = (1, 1, 0, 1, 0, 0)^\infty$. Then $x = \sum_{i \ge 1} a_i \beta^{-i} > 1.21 > 1$, and
     $(1 - a_{k+i})_{i \ge 1} \stackrel{L}{<} (a_i)_{i \ge 1}$ holds for every $k \ge 1$ with
     $a_k = 1$, yet $\sum_{i \ge 1} (1 - a_{4+i}) \beta^{-i} > 1.15 > 1$, so $(a_i)_{i \ge 1}$ is
     not the lazy expansion of $x$.
   - **Sharp amended statement (`lemma6_1_mpr` in `LazyCharacterisation.lean`)**: The $(\Leftarrow)$
     implication holds whenever $\sum_{i \ge 1} a_i \beta^{-i} \le 1$ (in particular, for $x = 1$).

4. **Chapter 6, Lemma 6.1$(\Rightarrow)$ and Theorem 6.1(b) (`main.tex`, lines 1050, 1063, and 1196) — Quantifier over $k$**
   - **Note**: Lemma 6.1$(\Rightarrow)$ states that for a lazy expansion of $x \ge 1$ with
     $\beta \in (\frac{1+\sqrt{5}}{2}, 2)$, $(1 - a_{k+i})_{i \ge 1} \stackrel{L}{<} (a_i)_{i \ge 1}$
     holds *whenever $a_k = 1$*. The proof (line 1063) checks only the leading index $k = 1$
     (0-indexed `k = 0`), where $a_1 = 1$ is forced by $\beta > \frac{1+\sqrt{5}}{2}$. For
     indices $k > 1$ with $a_k = 1$, the inequality can fail even when $x = 1$.
   - **Counterexample (`lemma6_1_counterexample` in `LazyCharacterisation.lean`)**: Take
     $\beta = \frac{22}{13} \in (\frac{1+\sqrt{5}}{2}, 2)$ and let $a$ be the lazy expansion of
     $1$ in base $\beta$. At $k = 9$ (0-indexed `k = 8`), $a_9 = 1$ while
     $(1 - a_{9+i})_{i \ge 1}$ exceeds $(a_i)_{i \ge 1}$ lexicographically.
   - **Sharp amended statement (`lemma6_1_head`, `lemma6_1_zero_mp`, and `theorem6_1_b` in `LazyCharacterisation.lean`)**:
     For $\beta \in (\frac{1+\sqrt{5}}{2}, 2)$ and a lazy expansion $(a_i)_{i \ge 1}$ of $x \ge 1$,
     $a_1 = 1$ and $(1 - a_{1+i})_{i \ge 1} \stackrel{L}{<} (a_i)_{i \ge 1}$ (the $k = 1$ case
     established in the proof).

## Source & Attribution

- **Title**: *Expansions of real numbers in non-integer bases and charaterisation of Lazy expansion of 1*
- **Author(s)**: Vorashil Farzaliyev
- **Copyright**: Copyright © 2024 Vorashil Farzaliyev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.10378 (`arXiv:2412.10378v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All declarations live inside `namespace Papers.arxiv_2412_10378` and are proved under standard
Lean axioms without additional axioms or unproved hypotheses. Binary digit sequences
$a_1, a_2, \dots \in \{0, 1\}$ are represented 0-indexed as `a : ℕ → Fin 2` with base-$\beta$
evaluation `evalBeta β a = ∑' n : ℕ, (a n : ℝ) * (β ^ (n + 1))⁻¹` and strict lexicographic
order `lexLt a b = Pi.Lex (· < ·) (· < ·) a b`.

Every compiled algorithm, definition, lemma, and theorem in `main.tex`
is formalized faithfully, with the sharp amended statements and compiling counterexamples for the
four statement discrepancies in Chapters 5 and 6 documented in
`## Formalization Notes`.

## Module Map

| Source Location (`arXiv:2412.10378v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Introduction, Ch. 3 ($\mathbb{S}_\beta(x)$), Ch. 4 (`Def. 4.1–4.4`) | [`Papers/arxiv_2412_10378/Basic.lean`](Papers/arxiv_2412_10378/Basic.lean) | `evalBeta`, `betaExpansionSet`, `lexLt`, `IsLazyExpansion`, `IsGreedyExpansion`, `IsUniqueExpansion`, `isUniqueExpansion_iff_isGreedy_and_isLazy` |
| Ch. 1 (`Alg. 1.1–1.2`, `Lem. 1.1–1.3`, `§1.3`), Ch. 2 `§2.1` | [`Papers/arxiv_2412_10378/Algorithms.lean`](Papers/arxiv_2412_10378/Algorithms.lean) | `alg1Map`, `lemma1_1`, `lemma1_2`, `greedyMap`, `greedyDigit`, `lemma1_3`, `lazyMap`, `lazyDigit`, `lazyDigit_evalBeta`, `mixedDigit`, `mixedDigit_evalBeta` |
| Ch. 2 `§2.2` (`Lem. 2.1`, length-3/4 swaps), Ch. 3 (`Lem. 3.1–3.2`) | [`Papers/arxiv_2412_10378/WordSwaps.lean`](Papers/arxiv_2412_10378/WordSwaps.lean) | `swapBlock3`, `lemma2_1`, `word3_100_eq_011_iff`, `existsUnique_tribonacci_root`, `fairCoinMeasure`, `lemma3_1`, `lemma3_2_of_infinitely_many`, `lemma3_2_ae` |
| Ch. 4 (`Def. 4.2–4.4` formulas), Ch. 5 (`Lem. 5.1–5.4`, `Thm. 5.1`) | [`Papers/arxiv_2412_10378/GreedyCharacterisation.lean`](Papers/arxiv_2412_10378/GreedyCharacterisation.lean) | `isGreedyExpansion_iff_digit_formula`, `isLazyExpansion_iff_digit_formula`, `lemma5_1_a`, `lemma5_1_b`, `lemma5_2_a`, `lemma5_2_b`, `lemma5_3`, `lemma5_4_a`, `lemma5_4_b`, `theorem5_1_a`, `theorem5_1_b`, `theorem5_1_b_counterexample` |
| Ch. 6 (`Lem. 6.1–6.2`, `Thm. 6.1`) | [`Papers/arxiv_2412_10378/LazyCharacterisation.lean`](Papers/arxiv_2412_10378/LazyCharacterisation.lean) | `isLazyExpansion_lazyDigit`, `lemma6_1_head`, `lemma6_1_zero_mp`, `lemma6_1_mpr`, `lemma6_2`, `theorem6_1_a`, `theorem6_1_b`, `theorem6_1_c`, `theorem6_1_b_counterexample`, `theorem6_1_c_counterexample`, `lemma6_1_counterexample`, `lemma6_1_gt_one_counterexample` |
| Umbrella export | [`Papers/arxiv_2412_10378.lean`](Papers/arxiv_2412_10378/) | Re-exports all modules above |
