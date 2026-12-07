# On Certain Fibonacci Representations (`arXiv:2403.15053`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the paper *On certain Fibonacci representations* by Kálmán Liptai, László Németh, Tamás Szakács, and László Szalay.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Kálmán Liptai, László Németh, Tamás Szakács, and László Szalay, *On certain Fibonacci representations* (`arXiv:2403.15053`, submitted 2024-03-22), together with their formal counterexamples and amended statements in Lean 4.

### 1. Sign Discrepancies in Section 3, Theorem 4

**Source location**: `main.tex`, Section 3, Theorem 4 (lines 405–415).

**Printed statement**: For integer initial values $w_0, w_1, w_2, w_3, w_4, w_5$, Theorem 4 states that if
$$a = \frac{3w_0 + 2w_1 - 7w_2 - w_3 + 4w_4 - w_5}{5}, \qquad b = \frac{-3w_0 - 2w_1 - 3w_2 + 6w_3 + 6w_4 - 4w_5}{5},$$
$$c = \frac{-4w_0 - w_1 + 11w_2 - 2w_3 - 7w_4 - 3w_5}{5}, \qquad d = 2w_1 + w_2 + 2w_3 - w_4,$$
$$e = \frac{w_0 + 3w_1 + w_2 - 3w_3 - w_4 + w_5}{2}, \qquad f = \frac{w_0 + w_1 - 3w_2 - w_3 + 3w_4 - w_5}{2},$$
then $w_n = (an + b)F_n + (cn + d)F_{n-1} + e + f(-1)^n$ is an integer sequence, and that the reversal of the statement also holds.

**Discrepancy**: Inverting the linear system at $n = 0, 1, 2, 3, 4, 5$ gives $+3w_5$ rather than $-3w_5$ in the numerator of $c$, and $-2w_1$ rather than $+2w_1$ in $d$:
$$c = \frac{-4w_0 - w_1 + 11w_2 - 2w_3 - 7w_4 + 3w_5}{5}, \qquad d = -2w_1 + w_2 + 2w_3 - w_4.$$

With the printed signs, both directions fail:
1. **Forward direction**: For $(w_0, w_1, w_2, w_3, w_4, w_5) = (0, 0, 0, 0, 0, 1) \in \mathbb{Z}^6$, the printed formulas yield $(a, b, c, d, e, f) = (-1/5, -4/5, -3/5, 0, 1/2, -1/2)$, giving $w_2 = -12/5 \notin \mathbb{Z}$. On the preprint's own example $(0, 1, 2, 6, 12, 26)$ immediately following Theorem 4, the printed formulas yield $c = -153/5$ and $d = 4$ (instead of $c = 3/5$ and $d = 0$), giving $w_0 = 4 \ne 0$ and $w_2 = -282/5 \notin \mathbb{Z}$.
2. **Reverse direction**: For Németh's domino-tiling walk parameters $(a, b, c, d, e, f) = (4/5, -4/5, 3/5, 0, 1/2, -1/2)$ (which satisfy $a \ne 0$, $c \ne 0$ and generate an integer sequence for all $n \in \mathbb{Z}$), the unique rational solution to the printed parameter system satisfies $17w_5 = -14$, so no integer tuple $(w_0, \dots, w_5) \in \mathbb{Z}^6$ exists (similarly, $(0, 0, 0, 0, 1, 0)$ yields $17w_5 = 11$).

**Lean verification (`Papers/arxiv_2403_15053/ModifiedProblem.lean`)**:
- `printedTheorem4_forward_witness`, `printedTheorem4_forward_false`, and `printedTheorem4_example_counterexample` refute the printed forward implication.
- `printedTheorem4_reverse_nemeth_counterexample`, `printedTheorem4_reverse_unit_counterexample`, and `printedTheorem4_reverse_false` refute the printed reversal.
- `theorem4_repaired_forward`, `theorem4_repaired_reverse`, and `theorem4_repaired_iff` prove both directions and the full equivalence for the amended formulas.

---

### 2. Swapped Coefficients in Section 1, Equation (3) (OEIS A129707)

**Source location**: `main.tex`, Section 1, Equation (3) (line 101).

**Printed statement**: For the inversion-count sequence $a_n$ of Fibonacci binary words of length $n$ (OEIS A129707), Equation (3) prints
$$a_{n-3} = \frac{5n^2 - 37n + 50}{50} F_n + \frac{4n - 4}{50} F_{n-1}.$$

**Discrepancy**: The rational polynomial coefficients of $F_n$ and $F_{n-1}$ are swapped. At $n = 3$, the printed expression evaluates to $-12/25 \notin \mathbb{Z}$, whereas $a_0 = 0$. The true identity is
$$a_{n-3} = \frac{4n - 4}{50} F_n + \frac{5n^2 - 37n + 50}{50} F_{n-1},$$
which under $n \mapsto n + 3$ and the three-step Fibonacci shift identity yields the preprint's subsequent formula $a_n = \frac{5n^2 - n - 4}{25} F_n + \frac{5n^2 + n}{50} F_{n-1}$.

**Lean verification (`Papers/arxiv_2403_15053/NormalForm.lean`)**:
- `not_printed_oeis2` refutes the printed formula at $n = 3$.
- `seqA129707_sub_three` and `forall_isInt_seqA129707` prove the corrected shift identity and integrality for all $n \in \mathbb{Z}$.

---

### 3. Minor Index and Sign Typos in Section 1 Prose Displays

1. **Line 108 prose identity**: The inline text before Equation (4) prints $F_{n-j} = F_n F_{-j} + F_{n-1} F_{-j+1}$ (which evaluates to $-1 \ne 1 = F_1$ at $n = 3, j = 2$), swapping $F_{-j}$ and $F_{-j+1}$. The displayed Equation (4) on line 110 has the exact coefficients $F_{n-j} = ((-1)^j F_{j-1}) F_n + ((-1)^{j+1} F_j) F_{n-1} = F_{-j+1} F_n + F_{-j} F_{n-1}$, formalized in `fib_sub_eq` and `fib_sub_natCast` and refuted in `not_printed_line108_fib_sub` (`Papers/arxiv_2403_15053/NormalForm.lean`).
2. **Line 136 Binet expansion**: The displayed expansion of $P_0(n) F_n + P_1(n) F_{n-1}$ prints $+$ instead of $-$ before $\frac{1}{\sqrt{5}}\left(P_0(n) + \frac{P_1(n)}{\beta}\right)\beta^n$ (the sign is written with $-$ in Section 2). The exact identity is formalized in `fibNormalForm_binet` and the $+$-sign display is refuted at $P_0 = 1, P_1 = 0, n = 1$ in `not_printed_line136_binet` (`Papers/arxiv_2403_15053/NormalForm.lean`).

## Source & Attribution

- **Title**: *On certain Fibonacci representations*
- **Author(s)**: Kálmán Liptai, László Németh, Tamás Szakács, László Szalay
- **Copyright**: Copyright © 2024 Kálmán Liptai, László Németh, Tamás Szakács, László Szalay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.15053 (`arXiv:2403.15053v1`, submitted 2024-03-22); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, and worked examples in the compiled text of `arXiv:2403.15053` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

In Section 3 (Theorem 4 of the preprint), the printed formulas for the parameters $c$ and $d$ contain two sign discrepancies (`-3w_5` in place of `+3w_5` in the numerator of $c$, and `+2w_1` in place of `-2w_1` in $d$) under which both directions of the characterization fail. Both directions have counterexamples formalized in Lean on explicit witnesses (including the preprint's own example), and the repaired characterization is proved in full (`theorem4_repaired_iff`). See `## Formalization Notes` for full details.

## Module Structure

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2403_15053.lean`](Papers/arxiv_2403_15053/) | Umbrella | Re-exports all four formalization modules |
| [`NormalForm.lean`](Papers/arxiv_2403_15053/NormalForm.lean) | Section 1 | Two-sided Fibonacci shift identities (`fib_sub_natCast`), normal-form reduction (`fibPolyCombo_eq_fibNormalForm`), degree bound (`natDegree_normalForm_le`), additive closure, C-finiteness (`isCFinite_fibNormalForm`, `isCFinite_fibPolyCombo`), and OEIS A010049 / A129707 examples |
| [`GeneralBinet.lean`](Papers/arxiv_2403_15053/GeneralBinet.lean) | Section 2.1 | General Binet polynomial decomposition over `ℝ` and `ℂ` (`fibPolyCombo_eq_binet`, `fibPolyCombo_complex_eq_binet`), characteristic polynomials `charPolyBinet` and `charPolyBinetComplex`, recurrence annihilation (`isSolution_ofMonic_charPolyBinet`, `isSolution_ofMonic_charPolyBinetComplex`), unequal-degree counterexample over `ℝ` (`natDegree_qPhi_unequalDeg_ne`), and equal-degree theorem over `ℚ` via `QuadraticAlgebra ℚ 1 1` (`degree_qPhi_eq_qPsi`, `charPolyBinet_rat_eq`) |
| [`SmallDegree.lean`](Papers/arxiv_2403_15053/SmallDegree.lean) | Section 2.2 | Binet forms, fourth- and sixth-order recurrences, exact integrality characterizations for linear-linear (`theorem1`), quadratic-quadratic (`theorem2`), and quadratic-linear (`theorem3`) Fibonacci combinations, and worked examples |
| [`ModifiedProblem.lean`](Papers/arxiv_2403_15053/ModifiedProblem.lean) | Section 3 | Modified sequences `w_n = (an+b)F_n + (cn+d)F_{n-1} + e + f(-1)^n` (`seqMod`), sixth-order recurrence (`seqMod_recurrence`), refutations of the printed Theorem 4 (`printedTheorem4_forward_false`, `printedTheorem4_reverse_false`), amended Theorem 4 (`theorem4_repaired_iff`), Németh's domino-tiling walk sequence (OEIS A054454), and Leonardo numbers (OEIS A001595) |
