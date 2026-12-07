# Formalization of `arXiv:2401.14125v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Hongnan Chen, Fenglin Huang, and Sihui Zhang,
> *"On the length of an arithmetic progression of the form $3^x+2^y$"*,
> `arXiv:2401.14125v1` (`math.NT`, `2024-01-25`),
> https://arxiv.org/abs/2401.14125v1.

## Formalization Notes

The notes below record mathematical statement and proof-step discrepancies found in the compiled source `On-the-length-of-an-arithmetic-progression.tex` (`arXiv:2401.14125v1`, dated `2024-01-25`) relative to standard arithmetic under the paper's standing assumptions, together with Lean 4 counterexamples and verified repairs.

### Statement and Proof-Step Discrepancies

#### 1. Representation of `9` in the Length-6 Example (Section 2, line 90)

* **Source location**: Section 2 (line 90 of `On-the-length-of-an-arithmetic-progression.tex`, `arXiv:2401.14125v1`).
* **Note**: In the explicit length-6 arithmetic progression `3, 5, 7, 9, 11, 13`, the text writes
  $$9 = 2^0 + 3^2,$$
  whereas $2^0 + 3^2 = 1 + 9 = 10 \ne 9$.
* **Lean counterexample**: Proved in [`Basic.lean`](Papers/arxiv_2401_14125/Basic.lean):
  ```lean
  example : (3 ^ 2 + 2 ^ 0 : ℕ) ≠ 9 := by decide
  ```
* **Formalized statement**: The intended representation is $9 = 3^0 + 2^3$, formalized in `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_six` (`Basic.lean`).

#### 2. Inequality Eq. (5) and Contradiction Claim in Proposition 2.12, Case 3(2) (lines 388–393)

* **Source location**: Section 2.3 (Proposition 2.12, lines 388–393 of `On-the-length-of-an-arithmetic-progression.tex`, `arXiv:2401.14125v1`).
* **Note**: Under $y_2 \le n - 3$, the proof substitutes into $5(a + 6d) < 6(a + 5d)$ as
  $$5(2^n + 1) < 6(3^m + 2^{n+3})$$
  (printing $2^{n+3}$ in place of $2^{n-3}$) and deduces Eq. (5):
  $$7 \cdot 2^{n-2} < 6 \cdot 3^m,$$
  then claims that combining Eq. (4) ($2^{n+1} > 239 \cdot 3^{m-4}$) and Eq. (5) gives a contradiction. In fact:
  1. Expanding $5(2^n + 1) < 6(3^m + 2^{n-3})$ gives $(20 - 3) \cdot 2^{n-2} = 17 \cdot 2^{n-2} < 6 \cdot 3^m$, rather than $7 \cdot 2^{n-2} < 6 \cdot 3^m$.
  2. The printed inequalities Eq. (4) and Eq. (5) are jointly consistent under all standing assumptions of Section 2 ($m \ge 9$, $m = \lfloor \log_3 a_1 \rfloor$, $n = \lfloor \log_2 a_1 \rfloor$, $a_1 = 2^n + 1$).
* **Lean counterexample**: `Papers.arxiv_2401_14125.prop2_8_eq2_4_and_eq2_5_satisfiable` in [`WeakDominance.lean`](Papers/arxiv_2401_14125/WeakDominance.lean) witnesses $m = 11$, $n = 19$, $a_1 = 2^{19} + 1 = 524289$, satisfying $9 \le m$, $\lfloor \log_3 a_1 \rfloor = 11$, $\lfloor \log_2 a_1 \rfloor = 19$, $239 \cdot 3^7 < 2^{20}$ (Eq. (4)), and $7 \cdot 2^{17} < 6 \cdot 3^{11}$ (Eq. (5)).
* **Formalized statement**: The corrected inequality $17 \cdot 2^{n-2} < 6 \cdot 3^m$ contradicts Eq. (4) because $17 \cdot 239 = 4063 > 3888 = 8 \cdot 6 \cdot 81$, proved unconditionally for all $m \ge 4$ and $n \ge 2$ in `Papers.arxiv_2401_14125.prop2_8_repaired_ineq_false` (`WeakDominance.lean`).

#### 3. Compatibility of Eq. (4) and Eq. (6) in Proposition 2.12, Case 3(2) (lines 397–402)

* **Source location**: Section 2.3 (Proposition 2.12, lines 397–402 of `On-the-length-of-an-arithmetic-progression.tex`, `arXiv:2401.14125v1`).
* **Note**: In the remaining subcase $y_2 = n - 1$, from $5(a + 3d) > 3(a + 5d)$ the proof derives Eq. (6):
  $$2^n > 238 \cdot 3^{m-4},$$
  and claims that combining Eq. (4) ($2^{n+1} > 239 \cdot 3^{m-4}$) and Eq. (6) gives a contradiction. Both Eq. (4) and Eq. (6) are lower bounds on $2^n$ and therefore cannot contradict one another.
* **Lean counterexample**: `Papers.arxiv_2401_14125.prop2_8_eq2_4_and_eq2_6_satisfiable` in [`WeakDominance.lean`](Papers/arxiv_2401_14125/WeakDominance.lean) witnesses $m = 11$, $n = 19$, $a_1 = 2^{19} + 1$, simultaneously satisfying $9 \le m$, $\lfloor \log_3 a_1 \rfloor = 11$, $\lfloor \log_2 a_1 \rfloor = 19$, Eq. (4) ($239 \cdot 3^7 < 2^{20}$), Eq. (6) ($238 \cdot 3^7 < 2^{19}$), and both intermediate bounds $5(3^{m-4} + 2^{n-1}) > 3(3^m + 2^{n-1})$ and $3(3^m + 2) < 4(3^{m-4} + 2^{n-1})$.
* **Amended statement and closure**: Using $a_1 = 2^n + 1$, $a_2 = 3^m + 2^{n-1}$, $a_3 = 3^m + 2^{y_3}$, and the progression identity $a_1 + a_3 = 2a_2$, we obtain $3^m + 2^{y_3} = 2 \cdot 3^m - 1$, i.e., $3^m - 1 = 2^{y_3}$, which has no solutions for $m \ge 9$ by `Nat.pow_sub_one_eq_two_pow_iff` (proved in `Papers.arxiv_2401_14125.prop2_8_of_ap7`, `WeakDominance.lean`).

### Minor Typographical & Formalization Notes

The following routine notation slips and tacit exclusions in the source proof text are resolved directly in the Lean formalization without affecting theorem statements:

* **Lemma 2.1 (line 125)**: Case (2) prints $\nu_3(3^{q_1} - 3^{q_2}) \ge 2 + \nu_2(3^{q_3} - 3^{q_4}) \ge 2 + \nu_3(d)$ with $\nu_2$ in place of $\nu_3$ on the middle term; `Papers.arxiv_2401_14125.five_hundred_le_of_ap7` (`Divisibility.lean`) uses `padicValNat 3 (3 ^ q₃ - 3 ^ q₄)`.
* **Proposition 2.11 (line 314)**: Case (1) prints $2 \cdot 2^{n+1}$ in place of $2(2^n + 1) = 2^{n+1} + 2$ before canceling $2$ to obtain $4 \cdot 3^{m-1} = 3 \cdot 2^{n-1}$; `Papers.arxiv_2401_14125.prop2_7_of_ap7` (`DominanceExclusion.lean`) uses the exact arithmetic identity.
* **Propositions 2.12 and 2.13 (Proposition 2.12, lines 348, 357, 375; Proposition 2.13, lines 411, 430, 434, 439, 447)**:
  * Line 375 omits the minus sign in $(2^n + 1) - (2^{n-1} + 3^{x_4})$.
  * Proposition 2.12 (lines 348, 357) bounds $x_4 \le m - 2$ and Proposition 2.13 (lines 447, 457, 465) bounds $y_4 \le n - 2$ without first proving $a_4 \ne 3^{m-1} + 2^{n-1}$ (which is only ruled out for $a_3$ in Proposition 2.11). The formalization proves $a_4 \ne 3^{m-1} + 2^{n-1}$ explicitly in `Papers.arxiv_2401_14125.fourth_ne_three_pred_add_two_pred_of_ap7` (`WeakDominance.lean`), from which $x_4 \le m - 2$ in Proposition 2.12 and $y_4 \le n - 2$ in Proposition 2.13 follow.
  * Proposition 2.13 writes $m > 11$ (line 411) and $d > 1000$ (lines 430, 439), whereas $y_4 > 4$ already follows from $m \ge 9$ ($3^8 = 6561 > 2^{12}$), and $a_j \ne 3^m + 4$ and $y_1 \ge 4$ already follow from $d \ge 500$ (Lemma 2.1). Line 434 also prints $a_j - a_4$ where $a_i - a_4 = 2(3^{m-1} + 1) - 2^{y_4}$ is divisible by $4$ (so $i = 2$, $j = 1$). `Papers.arxiv_2401_14125.prop2_9_of_ap7` proves the result directly from $m \ge 9$ and $d \ge 500$.

## Source & Attribution

* **Title**: *On the length of an arithmetic progression of the form $3^x+2^y$*
* **Authors / Creators**: Hongnan Chen, Fenglin Huang, and Sihui Zhang
* **Copyright Notice**: Copyright © 2024 Hongnan Chen, Fenglin Huang, and Sihui Zhang (retained under CC BY 4.0; no explicit copyright notice appears in the manuscript LaTeX body, while the publisher style file `ws-ijnt.cls` retains World Scientific Publishing Co. Pte. Ltd.'s class-file copyright).
* **Source URL & Identifier**: https://arxiv.org/abs/2401.14125v1 (`arXiv:2401.14125v1`, `2024-01-25`, staged from `On-the-length-of-an-arithmetic-progression.tex`).
* **Source License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
* **Disclaimer of Warranties**: The source work and this adaptation are provided without warranties as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License.
* **Modification / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2401_14125/` together with `README.md` are an AI-generated Lean 4 formalization adapted from the original preprint.
* **Non-Endorsement Notice**: No endorsement of this formalization or adapted work by the original authors is implied.

## Scope

This formalization covers **every** theorem, proposition, lemma, remark, and bounded enumeration in Sections 1–2 and Appendix A of `On-the-length-of-an-arithmetic-progression.tex` (`arXiv:2401.14125v1`). All results—including Iannucci's complete classification of integers with multiple representations as $3^a + 2^b$ (Proposition 1.1) and the exhaustive check for $\lfloor \log_3 a_1 \rfloor \le 8$ (Section 2 and Appendix A)—are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, without introducing custom axioms or external theorem parameters.

Main results exported through [`Papers.arxiv_2401_14125`](Papers/arxiv_2401_14125/):

* `Papers.arxiv_2401_14125.not_existsThreePowAddTwoPowAP_seven`: no strictly increasing arithmetic progression of length $7$ has all terms of the form $3^x + 2^y$ ($x, y \in \mathbb{N}$).
* `Papers.arxiv_2401_14125.length_le_six_of_existsThreePowAddTwoPowAP` & `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_iff_le_six`: a length $L$ arithmetic progression of the form $3^x + 2^y$ exists if and only if $L \le 6$.
* `Papers.arxiv_2401_14125.isGreatest_threePowAddTwoPowAP_length`: $6$ is the greatest element of $\{L \in \mathbb{N} \mid \mathrm{ExistsThreePowAddTwoPowAP}(L)\}$, realized by $3, 5, 7, 9, 11, 13$.
* `Papers.arxiv_2401_14125.length_le_six_of_int_ap`: extension to arbitrary non-constant arithmetic progressions in $\mathbb{Z}$ (with any nonzero step $d \in \mathbb{Z}$, increasing or decreasing).

## Module Overview & Source Correspondence

| Paper section | Description | Lean module | Headline declarations |
|:--- |:--- |:--- |:--- |
| Section 1, Proposition 1.1 | Duplicate representations as $3^a + 2^b$ (`{5, 11, 17, 35, 259}`) proved unconditionally via Lifting-the-Exponent, Laurent–Mignotte–Nesterenko two-logarithm bounds, and `665 / 1054` rational bracketing | [`Iannucci.lean`](Papers/arxiv_2401_14125/Iannucci.lean) | `Papers.arxiv_2401_14125.three_pow_add_two_pow_eq_iff_of_lt`, `Papers.arxiv_2401_14125.exists_ne_three_pow_add_two_pow_eq_iff`, `Papers.arxiv_2401_14125.ncard_three_pow_add_two_pow_eq_two`, `Papers.arxiv_2401_14125.ncard_three_pow_add_two_pow_le_one`, `Papers.arxiv_2401_14125.three_pow_sub_eq_two_pow_sub_lt`, `Papers.arxiv_2401_14125.two_pow_add_three_pow_one_eq_iff` |
| Sections 1–2, Theorem 1.2, Section 2 | Core definitions, AP normalizations, integer-AP reduction, length-6 witness `3, 5, 7, 9, 11, 13`, log bounds, and dominance predicates | [`Basic.lean`](Papers/arxiv_2401_14125/Basic.lean) | `Papers.arxiv_2401_14125.IsThreePowAddTwoPow`, `Papers.arxiv_2401_14125.ExistsThreePowAddTwoPowAP`, `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_of_int_ap`, `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_six`, `Papers.arxiv_2401_14125.IsThreeDominated`, `Papers.arxiv_2401_14125.IsTwoDominated`, `Papers.arxiv_2401_14125.IsThreeWeakDominated`, `Papers.arxiv_2401_14125.IsTwoWeakDominated` |
| Section 2 ($m \le 8$), Appendix A (Figure 1) | Exhaustive elimination of length-7 progressions with `a + 6 * d < 19683` (`Nat.log 3 (a + 6 * d) ≤ 8`) | [`SmallCases.lean`](Papers/arxiv_2401_14125/SmallCases.lean) | `Papers.arxiv_2401_14125.not_existsThreePowAddTwoPowAP_seven_of_lt_19683`, `Papers.arxiv_2401_14125.nine_le_log_three_of_ap7`, `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_six_lt_19683` |
| Section 2.1, Lemmas 2.1–2.2, Remark 2.3, Lemma 2.4 | Parity (`Odd`), positive $2$-exponent (`1 ≤ y`), step divisibility (`2 ∣ d`, `3 ∣ d`, `6 ∣ d`), and lower bound `500 ≤ d` for `9 ≤ Nat.log 3 (a + 6 * d)` | [`Divisibility.lean`](Papers/arxiv_2401_14125/Divisibility.lean) | `Papers.arxiv_2401_14125.two_dvd_of_ap7`, `Papers.arxiv_2401_14125.one_le_two_exp_of_ap7`, `Papers.arxiv_2401_14125.odd_of_ap7`, `Papers.arxiv_2401_14125.three_dvd_of_ap7`, `Papers.arxiv_2401_14125.six_dvd_of_ap7`, `Papers.arxiv_2401_14125.thirtyNine_le_a1_of_ap7`, `Papers.arxiv_2401_14125.five_hundred_le_of_ap7` |
| Section 2.2, Propositions 2.5–2.7 | Term-type classifications of `a₁, a₂, a₃, a₄` | [`TermTypes.lean`](Papers/arxiv_2401_14125/TermTypes.lean) | `Papers.arxiv_2401_14125.prop2_1_fourth_term`, `Papers.arxiv_2401_14125.prop2_1_of_ap7`, `Papers.arxiv_2401_14125.prop2_2_first_term`, `Papers.arxiv_2401_14125.prop2_2_second_term`, `Papers.arxiv_2401_14125.prop2_2_of_ap7`, `Papers.arxiv_2401_14125.prop2_3_third_term`, `Papers.arxiv_2401_14125.prop2_3_of_ap7` |
| Section 2.3, Propositions 2.8–2.11 | Dominance exclusions for triples, two-and-two balanced splits, and `a + 4 * d = 3^(m-1) + 2^(n-1)` | [`DominanceExclusion.lean`](Papers/arxiv_2401_14125/DominanceExclusion.lean) | `Papers.arxiv_2401_14125.prop2_4_no_three_threeDominated`, `Papers.arxiv_2401_14125.prop2_4_of_ap7`, `Papers.arxiv_2401_14125.prop2_5_no_three_twoDominated`, `Papers.arxiv_2401_14125.prop2_5_of_ap7`, `Papers.arxiv_2401_14125.prop2_6_of_ap7`, `Papers.arxiv_2401_14125.not_all_dominated_of_ap7`, `Papers.arxiv_2401_14125.prop2_7_of_ap7`, `Papers.arxiv_2401_14125.leading_three_dominated_of_ap7`, `Papers.arxiv_2401_14125.prop2_7_fourth_weak_dominated_of_ap7` |
| Section 2.3, Propositions 2.12–2.13 | Exclusion of `a + 3 * d = 3^(m-1) + 2^(n-1)`, `2`-weak dominance, and `3`-weak dominance, plus Case 3(2) formalization notes witnesses and repairs | [`WeakDominance.lean`](Papers/arxiv_2401_14125/WeakDominance.lean) | `Papers.arxiv_2401_14125.fourth_ne_three_pred_add_two_pred_of_ap7`, `Papers.arxiv_2401_14125.prop2_8_of_ap7`, `Papers.arxiv_2401_14125.prop2_9_of_ap7`, `Papers.arxiv_2401_14125.prop2_8_eq2_4_and_eq2_5_satisfiable`, `Papers.arxiv_2401_14125.prop2_8_eq2_4_and_eq2_6_satisfiable`, `Papers.arxiv_2401_14125.prop2_8_repaired_ineq_false` |
| Sections 1–2, Theorem 1.2 | Final theorem combining all cases | [`MainTheorem.lean`](Papers/arxiv_2401_14125/MainTheorem.lean) | `Papers.arxiv_2401_14125.not_existsThreePowAddTwoPowAP_seven`, `Papers.arxiv_2401_14125.length_le_six_of_existsThreePowAddTwoPowAP`, `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_iff_le_six`, `Papers.arxiv_2401_14125.isGreatest_threePowAddTwoPowAP_length`, `Papers.arxiv_2401_14125.length_le_six_of_int_ap` |

Discrepancies identified and repaired during formalization are documented in `## Formalization Notes`.

## Build & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --root Papers
```
