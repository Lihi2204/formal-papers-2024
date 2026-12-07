# Formalization of `arXiv:2408.15589v3` in Lean 4

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marco Aymone's paper on the positivity of weighted partial sums
$\sum_{n \le x} f(n) n^{-\sigma}$ of a Rademacher random multiplicative function in the regime
$\sigma \to 1/2^+$ (`arXiv:2408.15589v3`, `sign_changes_III_revision.tex`). All definitions,
intermediate lemmas, and main results are formalized and verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the positivity of some weighted partial sums of a random multiplicative function*
- **Author(s)**: Marco Aymone
- **Copyright**: Copyright © 2025 Marco Aymone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.15589 (`arXiv:2408.15589v3`); DOI: https://doi.org/10.1007/s00209-025-03842-3; *Mathematische Zeitschrift*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- **Namespace & modules**: `Papers.arxiv_2408_15589` across `Papers/arxiv_2408_15589/*.lean` (entry point: `Papers/arxiv_2408_15589/MainTheorem.lean`; no umbrella module).
- **Scope**: Formalizes the full mathematical argument of `sign_changes_III_revision.tex`
  (`arXiv:2408.15589v3`), including the definition and infinite-product realization of Rademacher
  random multiplicative functions, Billingsley's maximal inequality, the Bonami--Halász $L^m$
  moment inequality, the Rademacher--Menshov almost-sure convergence theorem, Hoeffding's
  sub-Gaussian prime-series bound (Lemma 2.2), the explicit Wirsing/Mertens/dyadic
  number-theoretic estimates (Lemmas 3.1–3.2), the tail supremum bound (Lemma 4.1), the Euler
  product probability bound (Lemma 4.2), and the main positivity results (Theorem 1.1 and
  Corollary 1.1).
- **Conditional convergence & explicit constants**:
  - For $\sigma \in (1/2, 1)$, the random series $\sum_{n \ge 1} f(n) n^{-\sigma}$ and
    $\sum_p f(p) p^{-\sigma}$ converge conditionally almost surely (not unconditionally in $\ell^1$),
    so Lemmas 2.1, 2.2, 4.1, and 4.2 represent the infinite sums via ordered partial-sum limits
    (`Filter.Tendsto`). The general-weight Lemma 2.1 (`lemma_maximal_inequality`,
    `lemma_maximal_inequality_of_three_le`) takes an explicit `Summable` guard for the
    right-hand series (discharged unconditionally for $a(n) = n^{-\sigma}$ with $\sigma > 1/2$
    in `lemma_maximal_inequality_rpow`, `lemma_maximal_inequality_rpow_of_three_le`, and
    `lemma_maximal_inequality_rpow_of_three_le_tendsto`).
  - For Billingsley's maximal inequality (Section 2.2.1, where the paper takes
    $\beta = \alpha \ge 1$ and $m \ge 4$), `billingsleyConst_le_rpow` proves the exponential
    bound `billingsleyConst α ≤ 64 ^ (4 * α)` for all $\alpha \ge 3/4$ (corresponding to
    $m \ge 3$), while `billingsleyConst_unbounded` records that `billingsleyConst α` diverges as
    $\alpha \to 1/2^+$.
  - Lemma 2.2 (`lemma_hoeffding`), Lemma 4.2 (`lemma_euler_product_probability`), Theorem 1.1
    (`theorem_principal`), and Corollary 1.1 (`corollary_principal`) are proved with exact
    non-asymptotic constants (strengthening the $1 + o(1)$ factors). In `theorem_principal`, the
    auxiliary half-$\delta$ bound `lemma_euler_product_probability_half_delta` (with scale
    $(\log\log x)^{-\delta/2}$) absorbs the complementary event probability to yield the exact
    exponent $-\frac{1}{2\theta} (\log x)^{2-2\theta} / (\log\log x)^{1+2\delta}$.

## Formalization Notes

The notes below record minor domain-boundary and formula adjustments made while formalizing
Marco Aymone, *"On the positivity of some weighted partial sums of a random multiplicative
function"* (`sign_changes_III_revision.tex`, `arXiv:2408.15589v3`,
*Mathematische Zeitschrift*, 2025). Where applicable, they are accompanied by a compiling Lean
counterexample on genuine inputs and amended statements proved under standard Lean axioms;
Theorem 1.1 and Corollary 1.1 hold verbatim.

### 1. Section 2.5, Lemma 2.2 — Denominator argument and non-asymptotic constant

- **Source location**: `sign_changes_III_revision.tex`, Section 2.5 (*Hoeffding's inequality*),
  Lemma 2.2.
- **Note**: Earlier preprint versions contained a typographical error writing
  $\log((\sigma - 1)^{-1})$ instead of $\log((\sigma - 1/2)^{-1})$ in the exponent of Lemma 2.2
  for $\sigma \in (1/2, 1)$ (corrected to $\log((\sigma - 1/2)^{-1})$ in `arXiv:2408.15589v3`).
  The source statement also includes an asymptotic $1 + o(1)$ factor as $\sigma \to 1/2^+$.
- **Formalized statements**: `Papers.arxiv_2408_15589.lemma_hoeffding`,
  `Papers.arxiv_2408_15589.lemma_hoeffding_neg`, and
  `Papers.arxiv_2408_15589.lemma_hoeffding_abs_tendsto`
  (`Papers/arxiv_2408_15589/TailHoeffding.lean`) prove the inequality with
  $\log((\sigma - 1/2)^{-1})$ and an explicit non-asymptotic constant (without a $1 + o(1)$
  factor), using the prime-sum bound `prime_rpow_two_mul_tsum_le`.

### 2. Section 3, Lemmas 3.1 and 3.2 — Lower endpoint $x \ge 2$ versus $x \ge e$

- **Source location**: `sign_changes_III_revision.tex`, Section 3 (*Some explicit Number Theory*),
  Lemma 3.1 (Eq. (3), lines 261–265) and Lemma 3.2 (lines 282–284).
- **Note**: Lemma 3.1 states that there exist positive constants $c_3, c_5 > 0$ such that
  for all $m \ge 4$ and all $x \ge 2$,
  $$\sum_{n \le x} \mu^2(n) (m - 1)^{\omega(n)} \le c_3 m x (\log x)^{c_5 m}.$$
  At $x = 2$, the left-hand side equals $\mu^2(1)(m-1)^0 + \mu^2(2)(m-1)^1 = 1 + (m - 1) = m$,
  which grows linearly in $m$. On the right-hand side, $\log 2 \in (0, 1)$, so
  $(\log 2)^{c_5 m} \to 0$ exponentially as $m \to \infty$, violating the inequality for every
  choice of $c_3, c_5 > 0$ once $m \ge 4$ is sufficiently large. (In the proof of Lemma 3.1 on
  line 278, Mertens's estimate is invoked for $x \ge 10$, and in Section 4 the lemmas are applied
  at $\log x = (\sigma - 1/2)^{-1/\theta} \to \infty$.)
- **Lean 4 counterexample**:
  `Papers.arxiv_2408_15589.lemma_explicite_estimate_partial_sum_counterexample_two` in
  `Papers/arxiv_2408_15589/ExplicitNumberTheory.lean` proves that for any $c_3, c_5 > 0$ there
  exists $m \ge 4$ such that $c_3 m \cdot 2 (\log 2)^{c_5 m} < \sum_{n \le 2} \mu^2(n)(m-1)^{\omega(n)}$.
- **Formalized statements**: `Papers.arxiv_2408_15589.lemma_explicite_estimate_partial_sum`
  (`Papers/arxiv_2408_15589/ExplicitNumberTheory.lean`) proves Lemma 3.1 for all $m > 2$
  (generalizing $m \ge 4$) and all $x \ge e$ (`Real.exp 1 ≤ x`, where $\log x \ge 1$), and
  `Papers.arxiv_2408_15589.lemma_evaluacao_da_serie` propagates the amended hypothesis
  `Real.exp 1 ≤ x` to Lemma 3.2.

### 3. Section 4, Lemma 4.2 — Explicit non-asymptotic constants and half-$\delta$ scale

- **Source location**: `sign_changes_III_revision.tex`, Section 4 (*Proof of the main result*),
  Lemma 4.2 and Eq. (5).
- **Note**: In Lemma 4.2, the Euler product representation introduces a deterministic term
  $-\frac{1}{2}\log((\sigma - 1/2)^{-1}) + O(1)$, and the probability lower bound is stated with
  an asymptotic $(1 + o(1))$ factor in the exponent. To give exact non-asymptotic bounds that
  absorb both the deterministic drift and the $(1 + o(1))$ factor without weakening the main
  results, the formalization proves the exact non-asymptotic Lemma 4.2 bound directly and also
  proves an auxiliary $\delta/2$ threshold variant for the Theorem 1.1 combination.
- **Formalized statements**: `Papers.arxiv_2408_15589.lemma_euler_product_probability`
  (`Papers/arxiv_2408_15589/EulerProduct.lean`) proves the verbatim non-asymptotic lower bound
  $1 - \exp\bigl(-\frac{1}{2\theta}\frac{(\log x)^{2-2\theta}}{(\log\log x)^{1+2\delta}}\bigr)$
  for the event $\sum_{n=1}^\infty f(n) n^{-\sigma} \ge \exp\bigl(-2\frac{(\log x)^{1-\theta}}{(\log\log x)^{\delta}}\bigr)$,
  while `Papers.arxiv_2408_15589.lemma_euler_product_probability_half_delta` proves the companion
  lower bound $1 - \exp\bigl(-\frac{1}{2\theta}\frac{(\log x)^{2-2\theta}}{(\log\log x)^{1+2\delta}}\bigr)$
  for the tighter event $\sum_{n=1}^\infty f(n) n^{-\sigma} \ge \exp\bigl(-\frac{1}{2}\frac{(\log x)^{1-\theta}}{(\log\log x)^{\delta/2}}\bigr)$
  (via `euler_product_probability_half_delta_compl`), allowing
  `Papers.arxiv_2408_15589.theorem_principal` (Theorem 1.1) and
  `Papers.arxiv_2408_15589.corollary_principal` (Corollary 1.1) to hold with verbatim constants.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2408_15589/Defs.lean` | §1.1, §2.1 | `IsRademacherRMF`, `partialSum`, `tailSum`, `dirichletSeries`, `primeDirichletSeries`, `criticalScale`, `canonicalRademacherMeasure`, `isRademacherRMF_canonical` |
| `Papers/arxiv_2408_15589/MaximalMoment.lean` | §2.2, §2.2.1, §2.3 | `billingsleyTheta`, `billingsleyConst`, `billingsleyConst_le_rpow`, `billingsley_maximal_inequality`, `two_point_hypercontractive`, `bonami_halasz_moment_inequality` |
| `Papers/arxiv_2408_15589/TailHoeffding.lean` | §2.4 (Lemma 2.1), §2.5 (Lemma 2.2) | `rademacher_menshov_ae_tendsto`, `lemma_maximal_inequality`, `lemma_maximal_inequality_rpow`, `lemma_maximal_inequality_rpow_of_three_le_tendsto`, `prime_rpow_two_mul_tsum_le`, `primeDirichletSeries_ae_tendsto`, `lemma_hoeffding`, `lemma_hoeffding_neg`, `lemma_hoeffding_abs_tendsto` |
| `Papers/arxiv_2408_15589/ExplicitNumberTheory.lean` | §3 (Lemmas 3.1–3.2) | `chebyshev_theta_le`, `wirsing_squarefree_omega_bound`, `mertens_prime_reciprocal_bound`, `lemma_explicite_estimate_partial_sum`, `lemma_explicite_estimate_partial_sum_counterexample_two`, `lemma_evaluacao_da_serie` |
| `Papers/arxiv_2408_15589/EulerProduct.lean` | §4 (Lemma 4.2) | `euler_product_ae_lower_bound`, `lemma_euler_product_probability_half_delta`, `lemma_euler_product_probability` |
| `Papers/arxiv_2408_15589/MainTheorem.lean` | §4 (Lemma 4.1), §1.1 (Theorem 1.1, Corollary 1.1) | `billingsleyConst_unbounded`, `lemma_estimate_for_the_sup`, `theorem_principal`, `corollary_principal`, `canonical_theorem_principal_nonvacuous` |
