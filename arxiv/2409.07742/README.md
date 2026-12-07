# Formalization of `arXiv:2409.07742v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Taekyun Kim and Dae San Kim, *"A probabilistic proof of a recurrence relation for sums of values of degenerate falling factorials"* (`arXiv:2409.07742v1`).

## Formalization Notes

None.

All propositions, theorems, and limiting recurrences in `main.tex` (`arXiv:2409.07742v1`, Sections 1–4) hold as stated under the paper's conventions ($\mathbb{N} = \{1, 2, 3, \dots\}$ and finite $k$-th degenerate moment in Theorem 3.1). Two minor typographical display slips appear in the source without affecting any theorem statement or proof: in Equation `(4)` (line 109), the summation index is printed as $k = 0$ while the summand uses $l$; and in the informal ellipsis of Equation `(21)` (line 229), the term $+(3)_{k,\lambda} P\{X > 3\}$ is omitted immediately before $-(3)_{k,\lambda} P\{X > 3\}$.

## Source & Attribution

- **Title**: *A probabilistic proof of a recurrence relation for sums of values of degenerate falling factorials*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2024 Taekyun Kim, Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.07742 (`arXiv:2409.07742v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every proposition, theorem, intermediate equation, and limiting identity in `arXiv:2409.07742v1` (Sections 1–4) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

All declarations live in `namespace Papers.arxiv_2409_07742` and are stated directly on canonical shared mathematical types:

- `degenerateDescFactorial` (`PaperLib.Combinatorics.Enumerative.DegenerateStirling`) for degenerate falling factorials $(x)_{k,\lambda}$,
- `Combinatorics.degenerateAscFactorial` (`PaperLib.Combinatorics.Enumerative.HeterogeneousStirling`) for degenerate rising factorials $\langle x \rangle_{k,\lambda}$,
- `degenerateStirlingSecond` (`PaperLib.Combinatorics.Enumerative.DegenerateBell`) for degenerate Stirling numbers of the second kind ${k \brace l}_\lambda$,
- `Bernoulli.degenerateBernoulli` and `Bernoulli.degenerateBernoulliNum` (`PaperLib.NumberTheory.BernoulliPolynomial.DegenerateBernoulli`) for Carlitz degenerate Bernoulli polynomials $\beta_{m,\lambda}(x)$ and numbers $\beta_{m,\lambda}$,
- `Polynomial.bernoulli`, `bernoulli`, and `bernoulliFun` (`Mathlib`) for classical Bernoulli polynomials and numbers,
- `MeasureTheory.Measure`, `MeasureTheory.IsProbabilityMeasure`, `MeasureTheory.integral`, and `MeasureTheory.Measure.uniformOfFinset` (`Mathlib`) for probability spaces, expectations, and the discrete uniform distribution on $\{0, 1, \dots, n\}$.

Theorem 3.1 is stated for measurable random variables $X : \Omega \to \mathbb{N}$ on an arbitrary probability space $(\Omega, \mu)$ under the standard finite-moment condition `Integrable (fun ω ↦ degenerateDescFactorial lam (X ω : ℝ) k) μ`, yielding convergence (`HasSum`) of the tail series to the Bochner expectation `∫ ω, degenerateDescFactorial lam (X ω : ℝ) k ∂μ`, together with the equivalence `integrable_degenerateDescFactorial_iff_summable_tail` showing that integrability of $(X)_{k,\lambda}$ is equivalent to summability of the tail series. Theorem 3.2 is proved via the paper's probabilistic argument (Theorem 3.1 $\to$ Equation `(22)` $\to$ uniform distribution on $\{0, 1, \dots, n\}$ $\to$ Equation `(23)` $\to$ Equation `(24)` $\to$ Theorem 3.2).

## Module Overview

- `Papers/arxiv_2409_07742.lean`: root export module.
- `Papers/arxiv_2409_07742/Defs.lean`: definitions and basic API for `powerSum` ($S_m(n)$) and `degFallingSum` ($S_{k,\lambda}(n)$), elementary identities for $S_1, S_2, S_3$, continuity in $\lambda \in \mathbb{R}$, and convergence $\lim_{\lambda \to 0} S_{k,\lambda}(n) = S_k(n)$.
- `Papers/arxiv_2409_07742/ClassicalAndAlgebraic.lean`: Section 1 classical Bernoulli sum and integral identities (Equations `(2)`–`(4)`) and Section 2 algebraic formulas and recurrences (Equations `(9)`–`(10)`, Proposition 2.1, Theorem 2.2, Equations `(14)`–`(15)`, Theorem 2.3, Equations `(17)`–`(19)`, Theorem 2.4).
- `Papers/arxiv_2409_07742/DegenerateMoment.lean`: Section 3 tail-sum formula for degenerate moments (Equation `(21)`, Theorem 3.1, integrability–summability equivalence, and Equation `(22)` for random variables supported almost surely in $\{0, 1, \dots, n\}$).
- `Papers/arxiv_2409_07742/ProbabilisticRecurrence.lean`: Section 3 uniform random variable specialization (Equations `(23)`–`(24)` and Theorem 3.2), Section 4 $\lambda \to 0$ limits recovering Equations `(4-1)`, `(4-2)`, and the Conclusion recurrence for $S_k(n)$, plus non-vacuity and hypothesis-sharpness witnesses.

## Result Index

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2409_07742.*`) | Module |
|:--- |:--- |:--- |
| Section 1, $S_1, S_2, S_3$ (lines 89–91) | `powerSum_one_eq_choose`, `six_mul_powerSum_two`, `powerSum_three_eq_sq` | `Defs.lean` |
| Eq. `(2)` (line 100) | `bernoulli_aeval_eq_sum_choose` | `ClassicalAndAlgebraic.lean` |
| Eq. `(3)` (line 104) | `sum_range_add_pow_eq_bernoulli` | `ClassicalAndAlgebraic.lean` |
| Eq. `(4)` (line 109) | `powerSum_eq_bernoulli_sum`, `powerSum_eq_intervalIntegral_bernoulli` | `ClassicalAndAlgebraic.lean` |
| Eq. `(4-1)` (line 110) | `powerSum_recurrence_forward`, `tendsto_degFallingSum_recurrence_forward_zero` | `ProbabilisticRecurrence.lean` |
| Eq. `(4-2)` (line 111) | `powerSum_recurrence_backward`, `tendsto_degFallingSum_recurrence_backward_zero` | `ProbabilisticRecurrence.lean` |
| Eq. `(8)` (line 138) | `degFallingSum` | `Defs.lean` |
| Eq. `(9)` (line 145) | `X_mul_sum_degExp_add`, `powerSeries_sum_degenerateDescFactorial_eq` | `ClassicalAndAlgebraic.lean` |
| Eq. `(10)` (lines 149–150) | `sum_range_degenerateDescFactorial_eq_sub`, `sum_range_degenerateDescFactorial_eq_sum` | `ClassicalAndAlgebraic.lean` |
| Proposition 2.1 (lines 154–159) | `degFallingSum_pred_eq_sum_degenerateBernoulliNum`, `degFallingSum_eq_sum_degenerateBernoulliNum` | `ClassicalAndAlgebraic.lean` |
| Theorem 2.2 (lines 163–168) | `degFallingSum_eq_sum_degenerateStirlingSecond` | `ClassicalAndAlgebraic.lean` |
| Eqs. `(14)`–`(15)` (lines 175–184) | `sum_choose_degenerateDescFactorial_one_mul_degFallingSum`, `degenerateDescFactorial_succ_sub_one_eq_sum` | `ClassicalAndAlgebraic.lean` |
| Theorem 2.3 (lines 186–191) | `degFallingSum_recurrence_forward` | `ClassicalAndAlgebraic.lean` |
| Eqs. `(17)`–`(19)` (lines 194–212) | `degenerateDescFactorial_eq_sum_sub_pred`, `degenerateDescFactorial_sub_pred`, `degenerateDescFactorial_eq_mul_degFallingSum_sub` | `ClassicalAndAlgebraic.lean` |
| Theorem 2.4 (lines 214–219) | `degFallingSum_recurrence_backward` | `ClassicalAndAlgebraic.lean` |
| Eq. `(21)` & Theorem 3.1 (lines 224–239) | `sum_range_diff_mul_measureReal_gt`, `hasSum_degenerateMoment`, `integral_degenerateDescFactorial_eq_tsum`, `integrable_degenerateDescFactorial_iff_summable_tail` | `DegenerateMoment.lean` |
| Eq. `(22)` (lines 240–245) | `sum_degenerateDescFactorial_mul_prob_eq_sum_tail`, `sum_degenerateDescFactorial_mul_prob_eq_double_sum` | `DegenerateMoment.lean` |
| Eq. `(23)` (lines 246–255) | `sum_degenerateDescFactorial_div_succ_of_uniform`, `sum_degenerateDescFactorial_div_succ_eq` | `ProbabilisticRecurrence.lean` |
| Eq. `(24)` (lines 256–271) | `degFallingSum_eq_prob_expansion` | `ProbabilisticRecurrence.lean` |
| Theorem 3.2 (lines 273–281) | `degFallingSum_recurrence_prob` | `ProbabilisticRecurrence.lean` |
| Section 4 Conclusion (lines 282–288) | `powerSum_recurrence_prob`, `tendsto_degFallingSum_recurrence_prob_zero` | `ProbabilisticRecurrence.lean` |
