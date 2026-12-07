# A Rapidly Converging Machin-like Formula for $\pi$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Oleg S. Alferov**, *A Rapidly Converging Machin-like Formula for $\pi$*, `arXiv:2403.09654v1` (November 2023).

## Formalization Notes

The notes below record two typographic discrepancies in the compiled LaTeX source `rapid.tex` of Oleg S. Alferov, *A Rapidly Converging Machin-like Formula for $\pi$* (`arXiv:2403.09654v1`), together with machine-checked counterexamples to the literal printed formulas and the corresponding amended theorems formalized in Lean 4.

### 1. Section 2.3, Fact 3, Eq. (9) (`\mlabel{maclaurin2}`, `rapid.tex` line 225)

- **Compiled source statement (`arXiv:2403.09654v1`)**: For $x \in [0, 1)$,
  $$\arctan x = \sum_{k=0}^K (-1)^k \frac{k^{2k+1}}{2k+1} + \varepsilon, \qquad |\varepsilon| \le \frac{x^{2K+3}}{2K+3}.$$
- **Note**: The numerator inside the summation is printed as the summation index power $k^{2k+1}$ rather than the variable power $x^{2k+1}$. Both the Maclaurin series displayed in Section 1 (`rapid.tex` line 67) and the proof of the Fact 3 Corollary in Section 7 (`rapid.tex` lines 1096–1106) expand the partial sum with $x^{2k+1}$. Under the literal $k^{2k+1}$ expression, at $x = 1/2 \in [0, 1)$ and $K = 1$ the sum evaluates to $0 - 1/3 = -1/3$, whereas $\arctan(1/2) > 0$ and $(1/2)^5 / 5 = 1/160 < 1/3$.
- **Lean counterexample**: `Papers.arxiv_2403_09654.not_arctan_maclaurin_literal_sum` in [`Preliminaries.lean`](Papers/arxiv_2403_09654/Preliminaries.lean).
- **Amended Lean statements**: `Papers.arxiv_2403_09654.arctan_maclaurin_error`, `Papers.arxiv_2403_09654.abs_arctan_sub_arctanMaclaurinPoly_le`, and `Papers.arxiv_2403_09654.abs_arctan_sub_arctanMaclaurinPoly_le_of_nonneg` in [`Preliminaries.lean`](Papers/arxiv_2403_09654/Preliminaries.lean).

### 2. Section 4.3.1, Eq. (21) (`\mlabel{compare-two-terms}`, `rapid.tex` lines 457 and 463)

- **Compiled source statement (`arXiv:2403.09654v1`)**:
  $$2 \arctan \frac{A_1}{B_2} = \arctan \frac{2 A_1 / B_1}{1 - (A_1 / B_1)^2} \le \arctan \frac{1}{q_0},$$
  with $\arctan(A_1 / B_2) \le \frac{1}{2} \arctan(1 / q_0)$ repeated on line 463.
- **Note**: On the left-hand side of Eq. (21) (and line 463), the denominator is printed with subscript $B_2$ instead of $B_1$. Eq. (21) is obtained by substituting Eq. (17) ($A_1 = |a_m|$, $B_1 = b_m$) into Eq. (13) ($|\arctan(a_m / b_m)| \le \frac{1}{2} \arctan(1 / q_0)$) and applying the double-angle tangent formula to $A_1 / B_1$, as confirmed by the right-hand side of Eq. (21) and lines 465–470. Because $A_1 > 0$ and $0 < B_1 < B_2$ for every starting denominator $q_0 > 1$ (for instance at $q_0 = 5$, where $A_1 = 4$, $B_1 = 956$, and $B_2 = 228488$), strict monotonicity of $\arctan$ gives $2 \arctan(A_1 / B_2) < 2 \arctan(A_1 / B_1)$, providing a counterexample to the literal equality with $B_2$.
- **Lean counterexample**: `Papers.arxiv_2403_09654.not_two_mul_arctan_remA_one_div_remB_two_eq` in [`SignedSeries.lean`](Papers/arxiv_2403_09654/SignedSeries.lean).
- **Amended Lean statements**: `Papers.arxiv_2403_09654.two_mul_arctan_remA_one_div_remB_one` and `Papers.arxiv_2403_09654.two_mul_arctan_remA_one_div_remB_one_le` in [`SignedSeries.lean`](Papers/arxiv_2403_09654/SignedSeries.lean).

## Source & Attribution

- **Title**: *A Rapidly Converging Machin-like Formula for $\pi$*
- **Author(s)**: Oleg S. Alferov
- **Copyright**: Copyright © 2023 Oleg S. Alferov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09654 (`arXiv:2403.09654v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All mathematical definitions, recurrences, asymptotic and explicit inequalities, precision bounds, and concrete full Machin-like identities from Sections 1–7 of `arXiv:2403.09654v1` — as well as the pure-integer algorithm in the companion script `machin-partial.py` — are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external `megatheorem` axioms or unproved conjecture hypotheses are used. All paper-specific declarations reside in `namespace Papers.arxiv_2403_09654`.

Two minor typographic discrepancies in the compiled equations of `arXiv:2403.09654v1` (Eq. (9) in Section 2.3 and Eq. (21) in Section 4.3.1) are recorded in `## Formalization Notes` alongside machine-checked counterexamples to the literal printed formulas and proofs of the intended statements.

## Section-to-Module Mapping

| Source section (`rapid.tex`, `arXiv:2403.09654v1`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| §1 Background, §2 General facts and notations, §7 Supplement | [`Preliminaries.lean`](Papers/arxiv_2403_09654/Preliminaries.lean) | Machin's formula (`pi_div_four_eq_machin`); `IsMachinFormula` and equivalence with `Real.IsMachinRelation`; decimal logarithm `lg` and `lehmerMeasure`; rational arctangent addition/evolution; integer recurrence `(firstStepA, firstStepB)` and impossibility of single-term Machin-like formulas for $q_0 > 1$ (`pi_div_four_ne_mul_arctan_one_div`); floor, ceiling, and `nearestInt` minimization (`abs_nearestInt_sub_le_half`, `abs_sub_nearestInt_div_mul_le`); Maclaurin remainder bound (`arctan_maclaurin_error`, `arctan_bounds_Ioo`) and exponential limit (`tendsto_one_add_div_rpow_exp`). |
| §3 The idea, §4.1 Starting term, §4.2 Reducing series, §4.3.1–4.3.2 Denominator growth | [`SignedSeries.lean`](Papers/arxiv_2403_09654/SignedSeries.lean) | Starting ratio `startRatio` and multipliers `startMultMinus`, `startMultPlus`, `startMult`; pure-integer cross-sum selection (`startMult_eq_startMultSelect`); finite all-positive ceiling-greedy Machin-like identity (`isMachinFormula_posGreedy`); finite signed nearest-integer Machin-like identity (`pi_div_four_eq_signed_machin`, `isMachinFormula_signed`); numerator halving (`two_mul_remA_succ_le`); second-term bound $q_1 \ge 2 q_0$ (`two_mul_le_denomQ_one`); quadratic step growth $q_{n+1} > q_n^2$ (`denomQ_sq_lt_succ`); doubly exponential bound $q_n > q_1^{2^{n-1}}$ (`denomQ_one_pow_two_pow_lt_denomQ`). |
| §4.3.3 Series length $N$, §4.4 Lehmer's measure, §5 Partial Lehmer bound | [`LehmerMeasure.lean`](Papers/arxiv_2403_09654/LehmerMeasure.lean) | First-step exponential bounds (`firstStepA_lt_pow`, `pow_lt_firstStepB`, `remB_one_lt_add_one_pow`); $m = \pi q_0 / 4 + O(1)$ (`abs_startMult_sub_pi_mul_div_four_lt`, `isBigO_startMult_sub_pi_mul_div_four`); $A_1 = O(q_0^{\pi q_0 / 4})$ (`remA_one_lt_exp_mul_rpow`, `isBigO_remA_one`); $N = O(q_0 \ln q_0)$ (`seriesLen_le_log_two_remA_one`, `isBigO_seriesLen_mul_log`); Lehmer bound $\lambda < 3 / \log_{10} q_0$ (`signedLehmerMeasure_lt_three_div_lg`) and $\lambda \to 0$ (`tendsto_signedLehmerMeasure_zero`); partial Lehmer upper bound (`signedLehmerMeasure_lt_partial_add_last`). |
| §5 Partial series, §6 Numerical experiment & `machin-partial.py` | [`PartialSeries.lean`](Papers/arxiv_2403_09654/PartialSeries.lean) | Geometric tail bound $\varepsilon_{\mathrm{tail}} < \varepsilon_1 / (1 - \varepsilon_1)$ (`tailError_lt_div_one_sub`); rational Maclaurin approximation `partialPiDivFourApprox` achieving precision $\tilde\varepsilon \le \varepsilon$ via $\varepsilon_1 = \varepsilon / (2 + \varepsilon)$ (`abs_pi_div_four_sub_partialPiDivFourApprox_le_eps`, `exists_partialPiDivFourApprox_lt_eps`); executable integer rounding `pyRoundDiv` and series generator `pyMachinSeries` proved equivalent to the analytical specification (`pi_div_four_eq_pyMachinSeries`); exact Machin-like identities for $q_0 = 5, 7, 8, 9, 10$ (`pi_div_four_eq_alferov_seven`, `pi_div_four_eq_alferov_eight`, `pi_div_four_eq_alferov_nine`, `pi_div_four_eq_alferov_ten`) and verified initial terms for $q_0 = 28$. |
| Paper umbrella | [`../arxiv-2403.09654.lean`](Papers/arxiv_2403_09654/) | Re-exports all four modules above. |
