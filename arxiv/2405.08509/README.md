# A classification of Markoff-Fibonacci $m$-triples

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of D. Alfaya, L. A. Calvo, A. Martínez de Guinea, J. Rodrigo, and A. Srinivasan, *A classification of Markoff-Fibonacci $m$-triples* (`arXiv:2405.08509`, `main.tex`).

## Source & Attribution

- **Title**: *A classification of Markoff-Fibonacci m-triples*
- **Author(s)**: D. Alfaya, L. A. Calvo, A. Martínez de Guinea, J. Rodrigo, A. Srinivasan
- **Copyright**: Copyright © 2024 D. Alfaya, L. A. Calvo, A. Martínez de Guinea, J. Rodrigo, A. Srinivasan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.08509 (`arXiv:2405.08509v2`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All definitions, identities, lemmas, propositions, and main theorems of `arXiv:2405.08509` are formalized unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2405_08509`:

- **Section 1 & Section 2 (`FibonacciBounds.lean`)**:
  - Ordered Markoff $m$-triples `IsMarkoffTriple` ($0 < x \le y \le z$ and $x^2 + y^2 + z^2 = 3xyz + m$, bridged to `TauCeti.markoffForm`), minimal Markoff $m$-triples `IsMinimalMarkoffTriple` ($z \ge 3xy$), Markoff–Fibonacci $m$-triples `IsMarkoffFibTriple`, index-level form `markoffFibM` and `IsMarkoffFibIndices`, and equivalence between value triples and index triples $2 \le a \le b \le c$.
  - Binet's formula (`binet_fib`), Fibonacci quotient bracketing (`fib_div_fib_mem_Icc_int`, `fib_div_fib_mem_Icc`) and Appendix A.2 rational sandwich bounds, Vajda's identity (`vajda_intFib`, `vajda_fib`), and the comparison between $F(c)$ and $3 F(a) F(b)$ (`fib_le_three_mul_iff`, `three_mul_lt_fib_iff`, `fib_eq_three_mul_iff`).
- **Section 3, Section 4.1 & Figure 1 (`Positivity.lean`)**:
  - Positivity and non-positivity lemmas (`markoffFibM_pos_of_add_add_one_le`, `markoffFibM_neg_of_three_le`, `markoffFibM_two_succ_le_zero`, `markoffFibM_two_succ_eq_zero_iff`, `markoffFibM_two_add_two`), complete positivity characterization (`markoffFibM_pos_iff`), minimal vs. non-minimal index characterization (`isMinimalMarkoffFibIndices_cases_iff`), non-minimal classification (`isNonMinimalMarkoffFib_iff`: $m = 2$ and $(1, F(b), F(b+2))$ for even $b > 2$, linked via `TauCeti.markoffVieta` in `markoffVieta_two_fib_branch`), minimal $2$-triple `(1, 1, 3)` (`markoffFibM_minimal_two`), and infinitude of $m > 0$ admitting minimal Markoff–Fibonacci $m$-triples (`infinite_markoffFib_m`).
- **Section 4.2 (`KaramataBounds.lean` & `IndexGap.lean`)**:
  - Coordinate anti-monotonicity (`markoffFibM_anti_left_right`, `markoffFibM_sandwich_of_minimal`), exponential Karamata envelopes $L_{A,t,C}$ and $U_{A,t,C}$ (`karamataLower_le_markoffFibM`, `markoffFibM_le_karamataUpper`), initial gap reduction (`c_eq_or_sub_one_of_four_le`), tight sum identity (`add_eq_sub_one_of_c_eq_sub_one`), small-$a$ index-gap bounds (`c_sub_two_le_of_a_eq_two_or_three`, `c_eq_or_sub_one_of_a_eq_two_or_three`), $c' = c - 1$ index-sum classification (`sum_a'_b'_cases_of_c_eq_sub_one`), exclusion of $(a, a') = (2, 2)$ (`not_a_eq_two_and_a'_eq_two_of_c_eq_sub_one`), and equality of maximal indices $c = c'$ for $c \ge 20$ (`c_eq_c'_of_twenty_le`).
- **Section 4.2, Section 4.3 & Section 1 Main Theorem (`Classification.lean`)**:
  - Small-index verification for $c < 20$ (`computationalCheck_under_twenty`), equal-maximal-index sum identity $a + b = a' + b'$ (`add_eq_add_of_c_eq_c'`), uniqueness of minimal Markoff–Fibonacci $m$-triples for $m \ne 21$ and exact two-element classification for $m = 21$ (`minimal_markoffFibTriple_unique_except_21`, `minimal_markoffFibTriple_21_iff`), and the complete classification theorem (`classification_markoffFib_triples`).

## Module Map

- `Papers/arxiv_2405_08509.lean`: Root export module importing all five paper modules.
- `Papers/arxiv_2405_08509/FibonacciBounds.lean`: Markoff–Fibonacci definitions, Binet formula, Vajda identity, and Fibonacci quotient bounds.
- `Papers/arxiv_2405_08509/Positivity.lean`: Sign analysis of $m(a,b,c)$, minimal/non-minimal characterizations, Markoff $2$-tree Vieta branch, and infinitude of $m$.
- `Papers/arxiv_2405_08509/KaramataBounds.lean`: Coordinate anti-monotonicity, Karamata exponential bounds $L_{A,t,C}$ and $U_{A,t,C}$, and initial index-gap reductions.
- `Papers/arxiv_2405_08509/IndexGap.lean`: Small-$a$ index-gap analysis, $c' = c - 1$ case analysis, and proof that $c = c'$ for $c \ge 20$.
- `Papers/arxiv_2405_08509/Classification.lean`: Small-index verification ($c < 20$), $a + b = a' + b'$ for $c = c'$, minimal uniqueness except $m = 21$, and main classification theorem.
