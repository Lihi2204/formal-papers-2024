# Polynomial-Time Algorithms for Weaver's Discrepancy Problem in a Dense Regime (`arXiv:2402.08545`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ben Jourdan, Peter Macgregor, and He Sun, *"Polynomial-Time Algorithms for
Weaver's Discrepancy Problem in a Dense Regime"* (`arXiv:2402.08545`).

All definitions, algorithms, intermediate lemmas, main theorems (both the $m \ge 221 d^2$
logarithmic-barrier algorithm and the improved $m \ge 49 d^2$ barrier-free algorithm, including
the odd-$m$ extension in Remark 2), and concrete complex DFT frame non-vacuity witnesses are
formalized completely and unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Polynomial-Time Algorithms for Weaver's Discrepancy Problem in a Dense Regime*
- **Author(s)**: Ben Jourdan, Peter Macgregor, He Sun
- **Copyright**: Copyright © 2024 Ben Jourdan, Peter Macgregor, He Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08545 (`arXiv:2402.08545v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All public declarations live in `namespace Papers.arxiv_2402_08545` and are re-exported through
`Papers/arxiv_2402_08545.lean`:

- `Papers/arxiv_2402_08545/Defs.lean`: Outer products (`outerProd`, `sumOuter`), isotropic and
  equal-norm frame predicates (`IsIsotropicFrame`, `HasEqualNormSq`), extreme Hermitian eigenvalues
  (`lambdaMax`, `lambdaMin`), condition number (`condNumber`), similarity-invariant principal
  matrix logarithm (`matrixLog`, coinciding with `cfc Real.log` on positive definite matrices),
  and the logarithmic barrier potential (`potential`).
- `Papers/arxiv_2402_08545/ArithmeticTime.lean`: Polynomial-time arithmetic primitives instrumented
  in `Cslib.Algorithms.Lean.TimeM ℕ` (Gaussian elimination determinant `detGaussTimeM` in
  $\le 4 d^3$ steps, Schur-complement/Gaussian matrix inversion `invGaussTimeM` in $\le 7 d^3$
  steps, outer products, matrix addition, barrier subtraction, quadratic form evaluation, and
  deterministic `argmaxListTimeM` / `argminListTimeM`).
- `Papers/arxiv_2402_08545/Preliminaries.lean`: Section 2 linear-algebraic and matrix-logarithm
  lemmas (`lem:amd`, `lem:det_product`, `lem:det_vs_tr`, `lem:MDL`, `lem:matrixlogrules`,
  `lem:condition`), Chebyshev's sum inequality (`lem:sum_prod_decreasing_funcs`), and certified
  scalar exponential/logarithmic bounds for the constants $221$ and $49$.
- `Papers/arxiv_2402_08545/FirstAlgorithm.lean`: Section 3 deterministic logarithmic-barrier
  Algorithm 1 (`alg1TimeM`, `alg1`), trace invariant (`alg1_trace_invariant`), $O(m^2 d^3)$
  running-time bound (`alg1TimeM_time_le`), potential-drop lemmas (`potential_drop_sum_eq`,
  `trace_pow_mul_outerProd_le`, `sum_log_one_sub_quadForm_ge`, `potential_drop_sum_ge`),
  gap and condition-number induction (`alg1_gap_and_cond_bound`), and Theorem 1 for even
  $m \ge 221 d^2$ (`theorem_alg1`).
- `Papers/arxiv_2402_08545/SecondAlgorithm.lean`: Section 4 deterministic barrier-free Algorithm 2
  (`alg2TimeM`, `alg2`, `alg2OddTimeM`), $O(m d^3 + m^2 d^2)$ running-time bounds
  (`alg2TimeM_time_le`, `alg2OddTimeM_time_le`), determinant lower bound
  (`alg2_log_det_lower_bound`), improved Theorem 1 for even $m \ge 49 d^2$ (`theorem_alg2`,
  Remark 1), odd-$m$ extension for odd $m \ge 49 d^2$ (`theorem_alg2_odd`, Remark 2), and concrete
  complex DFT frame non-vacuity witnesses (`dftFrame`, `theorem_alg1_witness`,
  `theorem_alg2_witness`, `theorem_alg2_odd_witness`).

## Correspondence with `arXiv:2402.08545`

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2402_08545.*`) | Notes |
| :--- | :--- | :--- |
| Theorem 1 (`theorem:alg1`, L283–297) | `theorem_alg1` | Even $m \ge 221 d^2$, deterministic Algorithm 1 in $\le 8 m^2 (d^3 + 1)$ ops |
| Remark 1 (L299–301) | `theorem_alg2` | Even $m \ge 49 d^2$, deterministic Algorithm 2 in $\le m (7 d^3 + 3 d^2 + m (2 d^2 + 2 d + 2))$ ops |
| Remark 2 (L304–306) | `theorem_alg2_odd` | Odd $m \ge 49 d^2$, $(m+1)/2$ iterations of Algorithm 2, $\lvert S_1 \rvert \ne \lvert S_2 \rvert$ |
| Lemma 2.1 (`lem:amd`, L382–384) | `card_mul_normSq_eq_dim` | $m \cdot \alpha = d$ |
| Lemma 2.2 (`lem:det_product`, L397–399) | `det_mul_eq` | $\det(AB) = \det(A)\det(B)$ |
| Lemma 2.3 (`lem:det_vs_tr`, L401–406) | `det_rpow_inv_le_trace_div`, `normalized_det_le_one` | $\det(A)^{1/d} \le \mathrm{tr}(A) / d$ via weighted AM–GM |
| Lemma 2.4 (`lem:MDL`, L411–416) | `matrixDeterminantLemma`, `det_sub_outerProd` | $\det(A + u v^*) = (1 + v^* A^{-1} u)\det(A)$ |
| Lemma 2.5 (`lem:matrixlogrules`, L418–428) | `trace_matrixLog_eq_log_det`, `trace_matrixLog_mul`, `matrixLog_mul_of_commute`, `matrixLog_inv` | All four matrix-logarithm identities (including non-commuting $\mathrm{tr}(\log(AB))$) |
| Lemma 2.6 (`lem:condition`, L443–448) | `condNumber_le_merikoski_virtanen` | Unconditional proof of the Merikoski–Virtanen condition-number bound |
| Algorithm 1 (`alg:alg1`, L476–495) | `alg1TimeM`, `alg1`, `alg1TimeM_time_le` | Instrumented in `Cslib.Algorithms.Lean.TimeM ℕ` |
| Equation (`eq:invariant`, L505) | `alg1_trace_invariant` | $\mathrm{tr}(u_j I - A_j) = d / 2$ for every iteration |
| Lemma 3.1 (`lem:gap_bound`, L511–516) | `alg1_gap_and_cond_bound` | $c_j \ge 1/3$ and $\kappa(u_j I - A_j) \le 3/2$ for $0 \le j \le m/2$ |
| Lemma 3.2 (`lem:pot_drop_part1`, L550–556) | `potential_drop_sum_eq` | Exact potential-drop sum identity |
| Equation (`eq:trace_ineq`, L604) | `trace_pow_mul_outerProd_le` | $\mathrm{tr}((X v v^*)^k) \le \mathrm{tr}(X^k (v v^*)^k)$ |
| Lemma 3.3 (`lem:aks_bound`, L590–596) | `sum_log_one_sub_quadForm_ge` | Concavity / Jensen lower bound on $\sum_{i \in \mathcal{B}_j} \log(1 - v_i^* (u_{j+1} I - A_j)^{-1} v_i)$ |
| Lemma 3.4 (`lem:sum_prod_decreasing_funcs`, L623–628) | `chebyshev_sum_ineq_monotone`, `chebyshev_sum_ineq_antitone`, `chebyshev_sum_ineq_antitoneOn_fin` | Chebyshev's sum inequality |
| Lemma 3.5 (`lem:i_minus_a_term`, L630–636) | `potential_drop_sum_ge` | Chebyshev-reduced lower bound on the sum of potential drops |
| Algorithm 2 (`alg:algo2`, L771–784) | `alg2TimeM`, `alg2`, `alg2OddTimeM`, `alg2TimeM_time_le`, `alg2OddTimeM_time_le` | Instrumented in `Cslib.Algorithms.Lean.TimeM ℕ` |
| Lemma 4.1 (`lem:nobarrierdet`, L792–797) | `alg2_log_det_lower_bound` | $\log\det(I - A_{m/2}) \ge -d \log 2 - 2 d^2 / m$ |

## Upstream Libraries Reused

- **Mathlib**: Complex `EuclideanSpace ℂ (Fin d)`, Hermitian spectral theorem
  (`Matrix.IsHermitian.spectral_theorem`), positive-definite matrix API (`Matrix.PosDef`),
  Schur-complement matrix determinant identity (`Matrix.det_add_replicateCol_mul_replicateRow`),
  weighted AM–GM (`Real.geom_mean_le_arith_mean_weighted`), Chebyshev's sum inequality
  (`Monotone.sum_mul_sum_le_card_mul_sum`), concavity of `Real.log` (`strictConcaveOn_log_Ioi`),
  and mean-value / exponential bounds (`exists_hasDerivAt_eq_slope`, `Real.exp_bound`).
- **TauCeti**: Hermitian continuous functional calculus logarithm and spectrum API
  (`TauCeti.Analysis.Matrix.Exponential.Log`, `TauCeti.Analysis.Matrix.Spectrum`,
  `TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog`).
- **Cslib**: Deterministic time-complexity monad `Cslib.Algorithms.Lean.TimeM ℕ`.

## Joint Non-Vacuity Witnesses

To verify that all standing and local hypotheses of the main theorems are jointly satisfiable on
genuinely complex, non-degenerate instances, `SecondAlgorithm.lean` constructs scaled complex
discrete Fourier transform frames `dftFrame d m` ($v_{j,r} = m^{-1/2} e^{2\pi i j r / m}$) and
proves:

- `theorem_alg1_witness`: $d = 2, m = 884$ (even, $m = 221 d^2$, complex isotropic equal-norm frame).
- `theorem_alg2_witness`: $d = 2, m = 196$ (even, $m = 49 d^2$, complex isotropic equal-norm frame).
- `theorem_alg2_odd_witness`: $d = 3, m = 441$ (odd, $m = 49 d^2$, complex isotropic equal-norm frame).
