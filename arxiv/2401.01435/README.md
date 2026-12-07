# Nilpotent Polynomials over $\mathbb{Z}$ (`arXiv:2401.01435v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sayak Sengupta's paper *Nilpotent polynomials over $\mathbb{Z}$*
(`arXiv:2401.01435v4`), covering all definitions, examples, facts, lemmas, remarks, theorems, and
corollaries across Sections 1–4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Nilpotent polynomials over $\mathbb{Z}$*
- **Author(s)**: Sayak Sengupta
- **Copyright**: Copyright © 2024 Sayak Sengupta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.01435 (`arXiv:2401.01435v4`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2401_01435` and are re-exported by the root
umbrella `Papers/arxiv_2401_01435.lean`:

- `Papers/arxiv_2401_01435/Defs.lean`: positive-time polynomial orbits `orbit`, nilpotency
  `IsNilpotentAt` and `nilpotencyIndex`, polynomial degree/index strata `nilpotentSet`,
  `nilpotentIndexSet`, and `nilpotentIndexDegSet`, Definition 1.1 finite/nilpotent integer sequence
  sets `IsFinitePolyIntSeq`, `nilpotentIntSeqSet`, and `nilpotentIntSeq` (with their exact
  `finiteOrbitSeq` bridge), step bound `nilpotentStepBound` ($C_r$), iterate differences
  `iterDiff` ($u_i(r)$), associated finite orbit sequences `finiteOrbitSeq`, polynomial and
  recurringly nilpotent sequence predicates, and the Section 1.2 examples.
- `Papers/arxiv_2401_01435/Tools.lean`: Section 2 tools (`ConsecutiveStepAt` and Lemma 2.1,
  Lagrange interpolation integrality Lemma 2.2, rational evaluation prime-divisor inclusion
  Fact 2.3, sign-conjugation bijection `negConj` Fact 2.4, and integer scaling reductions
  $v(x) = u(ax)/a$).
- `Papers/arxiv_2401_01435/BaseClassification.lean`: explicit classifications of $N_1$, $N_{-1}$,
  and $N_0$ for both finite nilpotent integer sequences (Facts 1.2, 1.3, and 1.4) and integer
  polynomials.
- `Papers/arxiv_2401_01435/SmallClassificationTwo.lean`: explicit 6-family classifications of $N_2$
  and $N_{-2}$ with exact nilpotency indices and finite orbit sequences (Theorem 3.2 and
  Corollary 3.3).
- `Papers/arxiv_2401_01435/SmallClassification.lean`: explicit 8-family classifications of $N_3$
  and $N_4$ with exact nilpotency indices and finite orbit sequences (Theorems 3.4 and 3.5).
- `Papers/arxiv_2401_01435/MainResults.lean`: general nilpotency-index bounds, maximum nilpotency
  index $m_{\mathrm{max}}(r)$ (for both polynomial and finite-sequence strata), finite-sequence
  classifications for $|r| \in \{2, 3, 4\}$, classifications of $N_{r, |r|}$ for $|r| \ge 4$
  (Theorems 1.5, 1.6, 4.1, 4.3 and Corollaries 4.2, 4.4), and Section 4.2 closing sharpness and
  non-divisibility results.
- `Papers/arxiv_2401_01435/PolynomialSequences.lean`: characterizations and classifications of
  recurringly nilpotent and bounded integer polynomial sequences (Section 4.2 Remark, Theorem 4.7,
  Remark 4.8, Theorems 4.9 and 4.10, and Corollary 4.11).

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Definition 1.1 (`L103-112`) | `Defs.lean` | `orbit`, `IsNilpotentAt`, `nilpotencyIndex`, `zero_isNilpotentAt`, `nilpotencyIndex_zero`, `nilpotentSet`, `nilpotentIndexSet`, `nilpotentIndexDegSet`, `nilpotentIndexSet_eq_iUnion`, `pairwise_disjoint_nilpotentIndexDegSet`, `nilpotentSet_eq_iUnion`, `pairwise_disjoint_nilpotentIndexSet`, `IsFinitePolyIntSeq`, `nilpotentIntSeqSet`, `nilpotentIntSeq`, `finiteOrbitSeq_mem_nilpotentIntSeqSet`, `mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq`, `mem_nilpotentIntSeq_iff_exists_finiteOrbitSeq`, `nilpotentIntSeqSet_nonempty_iff`, `pairwise_disjoint_nilpotentIntSeqSet` |
| $m_{\mathrm{max}}(r)$ formula (`L119-122`) | `MainResults.lean` | `maxNilpotencyIndex`, `isGreatest_maxNilpotencyIndex`, `isGreatest_maxNilpotencyIndex_intSeq` |
| Eqs. `(1.1)`–`(1.2)` (`L131-137`) | `Defs.lean` | `nilpotentStepBound`, `isGreatest_nilpotentStepBound`, `iterDiff`, `iterDiff_dvd_iterDiff_of_le` |
| Fact 1.2 (`L147-149`) | `BaseClassification.lean` | `nilpotentIntSeqSet_one_eq_one`, `nilpotentIntSeqSet_one_eq_two`, `nilpotentIntSeqSet_one_eq_three`, `nilpotentIntSeqSet_one_eq_empty_of_three_lt`, `nilpotentIntSeq_one_eq`, `mem_nilpotentSet_one_iff`, `mem_nilpotentIndexSet_one_iff`, `nilpotencyIndex_le_three_of_mem_one` |
| Fact 1.3 (`L153-155`) | `BaseClassification.lean` | `nilpotentIntSeqSet_neg_one_eq_one`, `nilpotentIntSeqSet_neg_one_eq_two`, `nilpotentIntSeqSet_neg_one_eq_three`, `nilpotentIntSeqSet_neg_one_eq_empty_of_three_lt`, `nilpotentIntSeq_neg_one_eq`, `mem_nilpotentSet_neg_one_iff`, `mem_nilpotentIndexSet_neg_one_iff`, `nilpotencyIndex_le_three_of_mem_neg_one` |
| Fact 1.4 (`L159-161`) | `BaseClassification.lean` | `nilpotentIntSeqSet_zero_eq_one`, `nilpotentIntSeqSet_zero_eq_two`, `nilpotentIntSeqSet_zero_eq_empty_of_two_lt`, `nilpotentIntSeq_zero_eq`, `mem_nilpotentSet_zero_iff`, `mem_nilpotentIndexSet_zero_iff`, `nilpotencyIndex_le_two_of_mem_zero` |
| Theorem 1.5 (`L169-171`) | `MainResults.lean` | `nilpotencyIndex_le_natAbs_add_two` |
| Theorem 1.6 (`L173-175`) | `MainResults.lean` | `mem_nilpotentIndexSet_natAbs_of_five_le_iff` |
| Definition 1.7 (`L179-181`) | `Defs.lean` | `GeneratesSeq`, `IsPolynomialSeq`, `IsNilpotentSeq`, `IsRecurringlyNilpotentSeq`, `isRecurringlyNilpotentSeq_iff_isPeriodicPt_zero` |
| Section 1.2 Examples (`L196-207`) | `Defs.lean` | `X_sub_C_mul_mem_nilpotentIndexSet`, `X_sub_C_div_mem_nilpotentIndexSet`, `example_N_2_4_3`, `example_N_3_3`, `example_not_mem_nilpotentSet_3` |
| Lemma 2.1 (`L215-221`) | `Tools.lean` | `ConsecutiveStepAt`, `consecutiveStepCount_le_stepBound` |
| Lemma 2.2 (`L235-237`) | `Tools.lean` | `int_coeff_of_lagrange_eq_eval`, `not_exists_int_poly_of_lagrange` |
| Fact 2.3 (`L249-251`) | `Tools.lean` | `primeDivisors`, `primeDivisors_eval_rat_subset`, `primeDivisors_subset_of_eval_rat`, `no_int_poly_eval_rat_of_prime_dvd` |
| Fact 2.4 (`L259-264`) | `Tools.lean` | `negConj`, `negConj_mem_nilpotentIndexDegSet_iff`, `negConj_bijOn_nilpotentIndexDegSet` |
| Definition 3.1 (`L274-276`) | `Defs.lean` | `finiteOrbitSeq`, `finiteOrbitSeq_getLast`, `finiteOrbitSeq_eq_append_zero` |
| Theorem 3.2 (`L280-296`) | `SmallClassificationTwo.lean`, `MainResults.lean` | `mem_nilpotentSet_two_iff`, `mem_nilpotentIndexSet_two_iff`, `nilpotencyIndex_le_four_of_mem_two`, `finiteOrbitSeq_of_mem_two`, `nilpotentIntSeq_two_eq` |
| Corollary 3.3 (`L350-366`) | `SmallClassificationTwo.lean`, `MainResults.lean` | `mem_nilpotentSet_neg_two_iff`, `mem_nilpotentIndexSet_neg_two_iff`, `nilpotencyIndex_le_four_of_mem_neg_two`, `finiteOrbitSeq_of_mem_neg_two`, `nilpotentIntSeq_neg_two_eq` |
| Theorem 3.4 (`L370-390`) | `SmallClassification.lean`, `MainResults.lean` | `mem_nilpotentSet_three_iff`, `mem_nilpotentIndexSet_three_iff`, `nilpotencyIndex_le_three_of_mem_three`, `finiteOrbitSeq_of_mem_three`, `nilpotentIntSeq_three_eq` |
| Theorem 3.5 (`L441-461`) | `SmallClassification.lean`, `MainResults.lean` | `mem_nilpotentSet_four_iff`, `mem_nilpotentIndexSet_four_iff`, `nilpotencyIndex_le_four_of_mem_four`, `finiteOrbitSeq_of_mem_four`, `nilpotentIntSeq_four_eq` |
| Theorem 4.1 (`L531-533`) | `MainResults.lean` | `nilpotencyIndex_le_of_gt_three`, `nilpotentSet_eq_biUnion_of_gt_three`, `nilpotentIntSeq_eq_biUnion_of_gt_three` |
| Corollary 4.2 (`L569-571`) | `MainResults.lean` | `nilpotencyIndex_le_natAbs_of_three_le`, `nilpotencyIndex_le_natAbs_add_two_of_le_two` |
| Theorem 4.3 (`L575-582`) | `MainResults.lean` | `mem_nilpotentIndexSet_self_of_gt_three_iff`, `eq_form_of_mem_nilpotentIndexSet_self` |
| Corollary 4.4 (`L610-617`) | `MainResults.lean` | `mem_nilpotentIndexSet_natAbs_of_lt_neg_three_iff` |
| Definitions 4.5 & 4.6 (`L631-637`) | `Defs.lean` | `IsNilpotentSeq`, `IsRecurringlyNilpotentSeq`, `GeneratesSeq`, `IsPolynomialSeq` |
| Section 4.2 Remark (`L646`) | `PolynomialSequences.lean` | `finite_range_of_isRecurringlyNilpotentSeq`, `finite_orbit_of_isRecurringlyNilpotentSeq`, `zero_mem_periodicPts_and_preperiodic_of_isRecurringlyNilpotentSeq` |
| Theorem 4.7 (`L653-660`) | `PolynomialSequences.lean` | `isRecurringlyNilpotentSeq_iff_exists_zero_pair`, `exists_minimal_zero_form_of_recurringlyNilpotent`, `eq_zero_of_ge_of_zero_succ`, `eq_zero_add_two_mul_of_zero_add_two`, `eq_add_two_mul_add_one_of_zero_add_two` |
| Remark 4.8 (`L675-677`) | `PolynomialSequences.lean` | `bdd_of_isRecurringlyNilpotentSeq` |
| Theorem 4.9 (`L682-692`) | `PolynomialSequences.lean` | `recurringlyNilpotent_form44_cases`, `recurringlyNilpotent_form44_unique`, `exists_generatesSeq_form44` |
| Theorem 4.10 (`L703-716`) | `PolynomialSequences.lean` | `recurringlyNilpotent_form45_cases`, `exists_generatesSeq_form45` |
| Corollary 4.11 (`L768-787`) | `PolynomialSequences.lean` | `IsBoundedPolynomialSeqForm`, `bounded_polynomialSeq_classification`, `isPolynomialSeq_and_bdd_of_boundedPolynomialSeqForm`, `isPolynomialSeq_and_bdd_iff_isBoundedPolynomialSeqForm` |
| Section 4.2 Closing Remarks (`L823-833`) | `MainResults.lean` | `stepBound_attained_of_ge_three`, `example_N_5_4_not_dvd` |

Minor statement adjustments and their companion counterexample theorems are documented in
[Formalization Notes](#formalization-notes).

## Formalization Notes

This section records minor statement discrepancies encountered while formalizing Sayak Sengupta,
*Nilpotent polynomials over $\mathbb{Z}$* (`arXiv:2401.01435v4`,
`main.tex`) in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Each item below is accompanied by a public counterexample
theorem in `namespace Papers.arxiv_2401_01435` and by the corresponding repaired statement, with
all downstream theorems in the paper proved in full.

1. **Section 1.2, second example (`main.tex:200`)**
   - *Source text*: For $r \in \mathbb{Z}$ and each positive integer $m$ dividing $r$, the
     polynomial $u_m(x) = x - r/m$ is nilpotent of index $m$.
   - *Formalization note*: At $r = 0$, every $m \ge 1$ divides $0$, and $u_m(x) = x$ evaluates to
     $0$ at $r = 0$ in a single step, so its nilpotency index is $1$ rather than $m$ whenever
     $m \ge 2$.
   - *Lean declarations*: `Papers.arxiv_2401_01435.counterexample_example_div_zero` witnesses the
     $r = 0, m = 2$ case; `Papers.arxiv_2401_01435.X_sub_C_div_mem_nilpotentIndexSet` proves the
     statement for all $r \ne 0$ and $m \ge 1$ with $m \mid r$ (`Defs.lean`).

2. **Section 1.1, Theorem 1.6 (`main.tex:173-175`) and Section 4.1,
   Corollary 4.4 (`main.tex:610-617`)**
   - *Source text*: Theorem 1.6 states that for $|r| \ge 5$ and $u$ nilpotent at $r$ of index $r$,
     $u(x) = (x - \varepsilon) + (x - \varepsilon)\cdots(x - \varepsilon r)p(x)$ where
     $\varepsilon = \mathrm{sgn}(r)$; Corollary 4.4 writes the nodal product for $r < -3$ as
     $(x + 1)\cdots(x + r)$.
   - *Formalization note*: For negative $r$ (where $\varepsilon = -1$), the nilpotency index is the
     positive integer $|r|$, and applying Fact 2.4 ($v(x) = -u(-x)$) to Theorem 4.3 maps
     $\prod_{j=1}^{|r|} (x - j)$ to $\pm \prod_{j=1}^{|r|} (x + j) =
     \pm \prod_{j=1}^{|r|} (x - j\varepsilon)$, whose final linear factor is
     $x + |r| = x - r = x - |r|\varepsilon$ rather than $x + r$ or $x - \varepsilon r$.
   - *Lean declarations*: `Papers.arxiv_2401_01435.counterexample_cor44_forward_endpoint_sign`
     and `Papers.arxiv_2401_01435.counterexample_thm16_forward_neg_five` exhibit a polynomial
     in $N_{-5, 5}$ outside the literal $(x + 1)\cdots(x + r)$ / $(x - \varepsilon)\cdots(x - \varepsilon r)$
     families at $r = -5$, while `Papers.arxiv_2401_01435.counterexample_cor44_endpoint_sign`
     and `Papers.arxiv_2401_01435.counterexample_thm16_neg_five` exhibit the $r = -5$ failure of
     membership when the final factor is written as $x + r = x - 5$;
     `Papers.arxiv_2401_01435.mem_nilpotentIndexSet_natAbs_of_lt_neg_three_iff` and
     `Papers.arxiv_2401_01435.mem_nilpotentIndexSet_natAbs_of_five_le_iff` state the explicit
     finite product over $j \in \{1, \dots, |r|\}$ (`MainResults.lean`).

3. **Section 1.1, Definition 1.7 (`main.tex:180-181`) and
   Section 4.2, Theorem 4.7(a) (`main.tex:656`)**
   - *Source text*: Remarks that a polynomial sequence $\{r_n\}_{n \ge 0}$ generated by
     $u \in \mathbb{Z}[x]$ being recurringly nilpotent is equivalent to $0$ being a periodic point
     of $u$ (or $r_0$ being a pre-periodic point of $u$).
   - *Formalization note*: Periodicity of $0$ under $u$ (or pre-periodicity of $r_0$ under $u$)
     characterizes recurring nilpotency once $\{r_n\}_{n \ge 0}$ visits $0$ at least once
     ($\exists m,\, r_m = 0$). Without hitting $0$, $u(x) = 2x$ has $0$ as a fixed point while
     generating $r_n = 2^n \ne 0$, and $u(x) = x$ has $r_0 = 1$ as a fixed point while generating
     $r_n = 1 \ne 0$.
   - *Lean declarations*:
     `Papers.arxiv_2401_01435.counterexample_isPeriodicPt_zero_not_recurringlyNilpotent` and
     `Papers.arxiv_2401_01435.counterexample_preperiodic_not_recurringlyNilpotent` witness both
     examples; `Papers.arxiv_2401_01435.isRecurringlyNilpotentSeq_iff_isPeriodicPt_zero` proves
     the equivalence including $\exists m,\, r_m = 0$ (`Defs.lean`), and
     `Papers.arxiv_2401_01435.zero_mem_periodicPts_and_preperiodic_of_isRecurringlyNilpotentSeq`
     proves both forward dynamical properties (`PolynomialSequences.lean`).

4. **Section 2, Lemma 2.2 (`main.tex:235-237`)**
   - *Source text*: States that if $p \in \mathbb{Q}[x]$ has $\deg(p) \le n - 1$ and agrees with
     $q \in \mathbb{Z}[x]$ at integers $r_0, \dots, r_{n-1}$ with $p(r_i) = r_{i+1}$, then
     $p \in \mathbb{Z}[x]$.
   - *Formalization note*: As used in the proof (`main.tex:241`) when factoring out
     $(x - r_0)\cdots(x - r_{n-1})$ and in Lagrange interpolation over
     $\{(r_0, r_1), \dots, (r_{n-1}, r_n)\}$, the evaluation nodes $r_0, \dots, r_{n-1}$ must be
     pairwise distinct; for instance, at $n = 2$ with $r = (0, 0, 0)$, $p(x) = \tfrac{1}{2}x$ and
     $q(x) = 0$ agree at $r_0 = r_1 = 0$ with $\deg(p) = 1 \le 1$, while $p \notin \mathbb{Z}[x]$.
   - *Lean declarations*: `Papers.arxiv_2401_01435.counterexample_lagrange_non_distinct` proves
     the non-distinct example; `Papers.arxiv_2401_01435.int_coeff_of_lagrange_eq_eval` and
     `Papers.arxiv_2401_01435.not_exists_int_poly_of_lagrange` include pairwise distinctness of
     $r_0, \dots, r_{n-1}$ (`Tools.lean`).

5. **Section 2, Fact 2.3 (`main.tex:249-251`)**
   - *Source text*: For $f \in \mathbb{Z}[x]$ with $f(a/b) = c/d$ and $\gcd(c, d) = 1$, prints
     $P(b) \not\supset P(d)$.
   - *Formalization note*: Both the proof (`main.tex:253-255`) and every Section 3 application use
     the prime-divisor inclusion $P(d) \subseteq P(b)$ for non-zero denominators $b \ne 0, d \ne 0$
     (printed with an unintended negation in $\not\supset$). For $f(x) = x$, $a = 2, b = 6, c = 1,
     d = 3$, one has $P(3) = \{3\} \subsetneq \{2, 3\} = P(6)$.
   - *Lean declarations*: `Papers.arxiv_2401_01435.counterexample_primeDivisors_eval_rat`
     establishes the strict inclusion example;
     `Papers.arxiv_2401_01435.primeDivisors_eval_rat_subset`,
     `Papers.arxiv_2401_01435.primeDivisors_subset_of_eval_rat`, and
     `Papers.arxiv_2401_01435.no_int_poly_eval_rat_of_prime_dvd` prove $P(d) \subseteq P(b)$ and
     its contrapositive (`Tools.lean`).

6. **Section 4.2, Theorem 4.10 (`main.tex:703-716`)**
   - *Source text*: Classifies recurringly nilpotent integer polynomial sequences of form `(4.5)`
     ($r_0, \dots, r_{m-1}, 0, r_{m+1}, 0, \dots$) into four families with $m \in \{0, 1, 2, 3\}$.
   - *Formalization note*: In the decomposition of Theorem 4.7 (`main.tex:663-671`) and throughout
     Cases 1–5 of the proof of Theorem 4.10, $m$ denotes the minimal index with $r_m = 0$ (so
     $r_i \ne 0$ for all $i < m$) and $r_{m+1} \ne 0$ (distinguishing `(4.5)` from `(4.4)`). If
     non-minimal $m$ is allowed, $u(x) = 1 - x$ generates $(0, 1, 0, 1, \dots)$, which satisfies
     $r_{4 + 2k} = 0$ and $r_5 = 1 \ne 0$ at $m = 4 > 3$.
   - *Lean declarations*: `Papers.arxiv_2401_01435.counterexample_form45_nonminimal_m` records
     the $m = 4$ example; `Papers.arxiv_2401_01435.recurringlyNilpotent_form45_cases` states the
     minimal-zero-index hypotheses explicitly (`PolynomialSequences.lean`).
