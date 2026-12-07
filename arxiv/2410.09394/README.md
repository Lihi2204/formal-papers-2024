# Probabilistic Degenerate Derangement Polynomials (`arXiv:2410.09394v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Probabilistic degenerate derangement polynomials* by Taekyun Kim and Dae San Kim (`arXiv:2410.09394v1`, 2024-10-12), verified strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms.

## Source & Attribution

- **Title**: *Probabilistic degenerate derangement polynomials*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2024 Taekyun Kim, Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.09394v1 (`arXiv:2410.09394v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Status

All declarations live in `namespace Papers.arxiv_2410_09394` and are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized results**: All Section 1 and Section 2 definitions (`Combinatorics.degenerateAscFactorial` and `Combinatorics.degUnsignedStirlingFirst` from `PaperLib.Combinatorics.Enumerative.HeterogeneousStirling`, `degCompositionalLog`, `classicDerangementPoly`, `degDerangementPoly`, `degDerangementSecondPoly`, `probDegStirlingSecond`, `probDegBellPoly`, `probDegFubiniPoly`, `probDegDerangementPoly`, `probDegDerangementNum`, `probDegEulerNum`, `probDegRDerangementNum`, `probDegDerangementSecondPoly`), specialization identities for $Y = 1$, $x = 0$, $x = 1$, and $r = 0$, analyticity and formal Taylor expansions, **Theorems 2.1–2.5**, **Theorems 2.7–2.12**, and **Theorem 2.13**.
- **Repaired statements (with formal literal counterexamples)**: Theorems 2.1, 2.11, and 2.13 carry minor typographical discrepancies in the source preprint; the formalization proves the repaired theorems and exhibits concrete counterexamples to each literal printed statement (see [Formalization Notes](#formalization-notes)). Theorem 2.8 additionally records the tacit lower-bound assumption $1 \le r$ required by the binomial series $(t/(1-t))^r = \sum_{l=r}^\infty \binom{l-1}{r-1} t^l$, paired with the $r = 0$ identity `theorem_2_8_zero_order`.
- **Divergent result (not affirmed as stated)**: Theorem 2.6 (`main.tex:283-288`, `arXiv:2410.09394v1`) asserts an infinite alternating series identity whose right-hand side evaluates the derangement EGF Eq. (6) on the boundary of convergence at $-1$ and diverges everywhere at $n = 0$. Rather than asserting a vacuous or conditional theorem, the formalization proves an unconditional standard-Lean-axioms divergence and mismatch result (`Papers.arxiv_2410_09394.theorem_2_6_zero_ne`, `Papers.arxiv_2410_09394.theorem_2_6_literal_false`), standing-hypothesis non-vacuity (`Papers.arxiv_2410_09394.exists_standingHypotheses_witness`), all-$n$ divergence results, and the convergent Abel regularization as $r \to 1^-$.

## Divergent Result

- **Theorem 2.6 (`main.tex:283-288`, `arXiv:2410.09394v1`)**: Shown to diverge as stated under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) by `Papers.arxiv_2410_09394.not_summable_theorem_2_6_rhs_zero`, `Papers.arxiv_2410_09394.theorem_2_6_zero_ne`, and `Papers.arxiv_2410_09394.theorem_2_6_literal_false`, with standing-hypothesis non-vacuity proved in `Papers.arxiv_2410_09394.exists_standingHypotheses_witness`, all-$n$ divergence for $Y = 1$ and $Y \sim \Gamma(1, 1)$ ($\lambda = 0$) in `Papers.arxiv_2410_09394.not_summable_theorem_2_6_rhs_const_one` and `Papers.arxiv_2410_09394.not_summable_theorem_2_6_rhs_of_hasLaw_gammaMeasure_zero`, and $n = 0$ Abel regularization in `Papers.arxiv_2410_09394.hasSum_theorem_2_6_abel_zero` and `Papers.arxiv_2410_09394.tendsto_theorem_2_6_abel_zero`; see [Formalization Notes](#formalization-notes). Downstream results not formalized (depend on Theorem 2.6): None (no subsequent theorem in Section 2 depends on Theorem 2.6).

## Module Inventory

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2410_09394.lean` | Public root module importing all eight paper modules |
| `Papers/arxiv_2410_09394/Polynomials.lean` | Bridges for `Combinatorics.degenerateAscFactorial` and `Combinatorics.degUnsignedStirlingFirst`, `degCompositionalLog`, formal `degExp`/`degLog` identities |
| `Papers/arxiv_2410_09394/TaylorDegLog.lean` | `taylorSeries_comp_zero`, `degLog` power-series substitutions, `degLogParam` analytic parameterization |
| `Papers/arxiv_2410_09394/DerangementPolys.lean` | `classicDerangementPoly`, `degDerangementPoly`, `degDerangementNum`, `degDerangementSecondPoly`, and EGFs |
| `Papers/arxiv_2410_09394/ProbabilisticSetup.lean` | `partialSum`, affine closure of `0 ∈ interior (integrableExpSet Y μ)`, i.i.d. MGFs, distribution invariance, expectation EGFs |
| `Papers/arxiv_2410_09394/ProbabilisticDefs.lean` | Probabilistic Stirling/Bell/Fubini, derangement, Euler, $r$-derangement, and second-kind derangement sequences and specializations |
| `Papers/arxiv_2410_09394/DerangementIdentities.lean` | `theorem_2_1` (repaired), `theorem_2_1_zero`, `theorem_2_2_left`, `theorem_2_2_right`, `theorem_2_2`, `theorem_2_3`, `theorem_2_4`, `theorem_2_5` |
| `Papers/arxiv_2410_09394/HigherOrderAndSecondKind.lean` | `theorem_2_7_of_le`, `theorem_2_7_of_lt`, `theorem_2_8`, `theorem_2_8_zero_order`, `theorem_2_9`, `theorem_2_10_explicit`, `theorem_2_10_recurrence`, `theorem_2_11` (repaired), `theorem_2_12` |
| `Papers/arxiv_2410_09394/GammaAndErrata.lean` | `theorem_2_13` (repaired), `theorem_2_13_gammaMeasure`, Theorem 2.6 divergence/non-vacuity/Abel limit, literal counterexamples for Theorems 2.1, 2.11, and 2.13 |

## Source-to-Lean Correspondence

| Source Reference | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Eq. (3) ($\langle x \rangle_{k,\lambda}$) | `Combinatorics.degenerateAscFactorial`, `degenerateDescFactorial_neg_eq` | Formalized |
| Eqs. (6)–(8) | `classicDerangementPoly`, `degDerangementPoly`, `degDerangementSecondPoly` | Formalized |
| Eq. (12) (MGF neighborhood & $S_k$) | `zero_mem_interior_integrableExpSet_*`, `partialSum`, `mgf_partialSum`, `integral_degenerateDescFactorial_sum_eq` | Formalized |
| Eqs. (13)–(15), (17) | `probDegStirlingSecond`, `probDegBellPoly`, `probDegFubiniPoly`, `probDegDerangementPoly`, `probDegDerangementNum` | Formalized |
| Theorem 2.1 (`main.tex:178-187`) | `theorem_2_1`, `theorem_2_1_zero`, `theorem_2_1_literal_counterexample` | Repaired |
| Theorem 2.2 (`main.tex:200-205`) | `theorem_2_2_left`, `theorem_2_2_right`, `theorem_2_2` | Formalized |
| Theorem 2.3 (`main.tex:220-225`) | `theorem_2_3` | Formalized |
| Theorem 2.4 (`main.tex:239-244`) | `theorem_2_4` | Formalized |
| Theorem 2.5 (`main.tex:259-264`) | `theorem_2_5` | Formalized |
| Eq. (28) ($\mathcal{E}_{n,\lambda}^Y$) | `probDegEulerNum` | Formalized |
| Theorem 2.6 (`main.tex:283-288`) | `theorem_2_6_zero_ne`, `theorem_2_6_literal_false`, `not_summable_theorem_2_6_rhs_*`, `hasSum_theorem_2_6_abel_zero`, `tendsto_theorem_2_6_abel_zero` | Divergent as stated |
| Eq. (31) ($d_{n,\lambda}^{(r,Y)}$) | `probDegRDerangementNum`, `probDegRDerangementNum_zero_order` | Formalized |
| Theorem 2.7 (`main.tex:302-307`) | `theorem_2_7_of_le`, `theorem_2_7_of_lt` | Formalized |
| Theorem 2.8 (`main.tex:315-320`) | `theorem_2_8` (`1 ≤ r`), `theorem_2_8_zero_order` (`r = 0`) | Formalized |
| Theorem 2.9 (`main.tex:332-337`) | `theorem_2_9` | Formalized |
| Eq. (36) ($D_{n,\lambda}^Y(x)$) | `probDegDerangementSecondPoly`, `probDegDerangementSecondPoly_one_right` | Formalized |
| Theorem 2.10 (`main.tex:355-364`) | `theorem_2_10_explicit`, `theorem_2_10_recurrence`, `probDegDerangementSecondPoly_zero` | Formalized |
| Theorem 2.11 (`main.tex:378-383`) | `theorem_2_11`, `theorem_2_11_literal_counterexample`, `theorem_2_11_literal_counterexample_lam_zero` | Repaired |
| Eq. (41) (${j \brack l}_\lambda$, $\log_\lambda$) | `Combinatorics.degUnsignedStirlingFirst`, `PowerSeries.negDegLogSub`, `degCompositionalLog`, `degCompositionalLog_neg_mul_X_pow`, `degExp_neg_one_subst_degCompositionalLog_neg_mul_X` | Formalized |
| Theorem 2.12 (`main.tex:397-402`) | `theorem_2_12` | Formalized |
| Theorem 2.13 (`main.tex:422-427`) | `theorem_2_13`, `theorem_2_13_gammaMeasure`, `theorem_2_13_literal_counterexample` | Repaired |

## Canonical Upstream Carriers

- `PaperLib.Combinatorics.Enumerative.{Stirling, StirlingGenerating, DegenerateStirling, HeterogeneousStirling, DegenerateBell, FubiniPolynomial, DegenerateStirlingSecond}`: `Nat.signedStirlingFirst`, `degenerateDescFactorial`, `Combinatorics.degenerateAscFactorial`, `degenerateStirlingFirst`, `Combinatorics.degUnsignedStirlingFirst`, `degenerateStirlingSecond`, `degenerateBellPoly`, `degenerateFubiniPoly`, `PowerSeries.degExp`, `PowerSeries.degLog`, `PowerSeries.negDegLogSub`, `Real.degenerateExp`, `Combinatorics.degenerateStirlingFirstInv`.
- `PaperLib.Combinatorics.Derangements.Rencontre` & `Mathlib.Combinatorics.Derangements.Finite`: classical derangements.
- `Mathlib.Probability.Moments.{Basic, IntegrableExpMul, MGFAnalytic}`, `Mathlib.Probability.Distributions.Gamma`, `TauCeti.Probability.Moments.Basic`, `TauCeti.Probability.Independence.InfinitePi`, `TauCeti.Probability.Distributions.Gamma.Basic`: exponential-moment analyticity, infinite product i.i.d. sequences, and $\Gamma(\alpha, \beta)$ MGFs/moments.
- `TauCeti.Analysis.Analytic.{TaylorSeries, ExtractZeros}` & `PaperLib.Analysis.Analytic.TaylorHadamard`: `TauCeti.taylorSeries` and analytic derivative/Taylor API.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2410_09394
lake exe axioms --module Papers.arxiv_2410_09394
```

## Formalization Notes

This section records verified mathematical and typographical discrepancies in Taekyun Kim and Dae San Kim, *Probabilistic degenerate derangement polynomials* (`arXiv:2410.09394v1`, 2024-10-12; `main.tex`), together with the corresponding Lean 4 divergence proofs, counterexamples, and repaired statements proved under standard Lean axioms in `Papers/arxiv_2410_09394/`.

### 1. Theorem 2.6 — Alternating Series Identity (Divergent as Stated)

- **Source location**: `main.tex:283-288` (Theorem 2.6), derived from Eqs. (29)–(30) (`main.tex:270-281`).
- **Discrepancy**: Theorem 2.6 states that for all $n \ge 0$,
  $$\sum_{m=0}^{n} \binom{n}{m} \phi_{m,\lambda}^{Y}(1-x) \mathcal{E}_{n-m,\lambda}^{Y} = 2 e^{x-1} \sum_{m=0}^{\infty} \frac{(-1)^m}{m!} d_m(x) E[(S_m)_{n,\lambda}].$$
  In Eq. (29), the exponential generating function $\frac{1}{1-u} e^{(x-1)u} = \sum_{m=0}^{\infty} d_m(x) \frac{u^m}{m!}$ from Eq. (6) (which has radius of convergence $|u| < 1$ because of the simple pole at $u = 1$, or $u = -1$ under $u = -E[e_\lambda^Y(t)]$) is evaluated at $u = -E[e_\lambda^Y(t)]$. At $t = 0$, $E[e_\lambda^Y(0)] = 1$, so $u(0) = -1$ lies directly on the circle of convergence.
  - At $n = 0$, $E[(S_m)_{0,\lambda}] = 1$ for every probability space $(\Omega, \mu)$, random variable $Y$, and parameter $\lambda \in \mathbb{R}$, while $d_m(x)/m! = \sum_{k=0}^m (x-1)^k/k! \to e^{x-1} > 0$ as $m \to \infty$. Thus the $m$-th summand $\frac{(-1)^m}{m!} d_m(x) E[(S_m)_{0,\lambda}]$ fails to converge to $0$, so the right-hand series diverges everywhere (totalizing to $0$ under Lean's `tsum`), whereas the left-hand side is $\phi_{0,\lambda}^Y(1-x) \mathcal{E}_{0,\lambda}^Y = 1$.
  - More generally, for $Y = 1$ and any $\lambda, x \in \mathbb{R}$, $|(m)_{n,\lambda}| \ge 1$ for large $m$, so the right-hand series diverges for all $n \in \mathbb{N}$. For $Y \sim \Gamma(1, 1)$ at $\lambda = 0$, $E[S_m^n] \ge E[Y^n] = n! \ge 1$ for $m \ge 1$, so the series again diverges for all $n \in \mathbb{N}$.
  - No subsequent theorem in Section 2 cites or depends on Theorem 2.6.
- **Formalization**:
  - Universal $n = 0$ non-summability: `Papers.arxiv_2410_09394.not_summable_theorem_2_6_rhs_zero`
  - Unconditional $n = 0$ mismatch under all standing hypotheses: `Papers.arxiv_2410_09394.theorem_2_6_zero_ne`
  - Explicit negation of the literal universal statement (retaining `[IsProbabilityMeasure μ]`, `(0 : ℝ) ∈ interior (integrableExpSet Y μ)`, and `lam ≠ 0`): `Papers.arxiv_2410_09394.theorem_2_6_literal_false`
  - Standing-hypothesis non-vacuity witness on both `gammaMeasure 1 1` and `Measure.dirac ()`: `Papers.arxiv_2410_09394.exists_standingHypotheses_witness`
  - All-$n$ divergence on $Y = 1$ (any $\lambda$) and $Y \sim \Gamma(1, 1)$ ($\lambda = 0$): `Papers.arxiv_2410_09394.not_summable_theorem_2_6_rhs_const_one`, `Papers.arxiv_2410_09394.not_summable_theorem_2_6_rhs_of_hasLaw_gammaMeasure_zero`, `Papers.arxiv_2410_09394.not_summable_theorem_2_6_rhs_gammaMeasure_zero`
  - Abel-regularized identity for $|r| < 1$ and limit as $r \to 1^-$ at $n = 0$: `Papers.arxiv_2410_09394.hasSum_theorem_2_6_abel_zero`, `Papers.arxiv_2410_09394.tendsto_theorem_2_6_abel_zero`
- **Downstream results not formalized (depend on Theorem 2.6)**: None.

### 2. Theorem 2.1 — Omitted Degenerate Parameter Subscript $\lambda$ (Repaired)

- **Source location**: `main.tex:181` (Theorem 2.1).
- **Discrepancy**: The displayed statement reads $E[(x - Y)_{n,\lambda}] = d_{n,\lambda}^{Y}(x) - n d_{n-1}^{Y}(x)$, omitting the subscript $\lambda$ on the second term, whereas the generating-function proof (Eq. (18), `main.tex:169-171`) and the $x = 0$ specialization (`main.tex:185`) both have $d_{n-1,\lambda}^{Y}(x)$.
- **Counterexample**: At $n = 3$, $x = 0$, $\lambda = 1$, and $Y = 1$, the left-hand side is $(-1)_{3,1} = -6$, while the literal right-hand expression $d_{3,1}^1(0) - 3 d_{2,0}^1(0)$ evaluates to $0 - 3 \cdot 1 = -3 \ne -6$ (`Papers.arxiv_2410_09394.theorem_2_1_literal_counterexample`).
- **Repair**: Formalized with $d_{n-1,\lambda}^Y(x)$ in `Papers.arxiv_2410_09394.theorem_2_1` (along with `Papers.arxiv_2410_09394.theorem_2_1_zero`).

### 3. Theorem 2.11 — Summation Sign Index $(-1)^j$ vs. $(-1)^l$ (Repaired)

- **Source location**: `main.tex:381` (Theorem 2.11), originating in Eq. (40) (`main.tex:374`).
- **Discrepancy**: Line 374 changes the inner sign factor $(-1)^l$ from line 373 to $(-1)^j$ (alongside writing $E[\langle Y \rangle_{k,\lambda}]$ instead of $E[\langle Y \rangle_{l,\lambda}]$, which is corrected back to $l$ on lines 375 and 381 while keeping the sign typo $(-1)^j$).
- **Counterexamples**:
  - For $\lambda = 2 \ne 0$, $n = 2$, $x = 0$, $Y = 1$: the left-hand side equals $4$ whereas the literal $(-1)^j$ right-hand side equals $2$ (`Papers.arxiv_2410_09394.theorem_2_11_literal_counterexample`).
  - For $\lambda = 0$, $n = 2$, $x = 0$, $Y = 1$: the left-hand side equals $0$ whereas the literal $(-1)^j$ right-hand side equals $2$ (`Papers.arxiv_2410_09394.theorem_2_11_literal_counterexample_lam_zero`).
- **Repair**: Formalized with $(-1)^l$ in `Papers.arxiv_2410_09394.theorem_2_11`.

### 4. Theorem 2.13 — Classical vs. Degenerate Derangement Polynomial $d_k(x)$ (Repaired)

- **Source location**: `main.tex:425` (Theorem 2.13).
- **Discrepancy**: The displayed theorem writes $d_{k,\lambda}(x)$ in place of the classical derangement polynomial $d_k(x)$ obtained in the proof via Eq. (6) (Eq. (42), `main.tex:410-414`).
- **Counterexample**: For $Y \sim \Gamma(1, 1)$, $n = 2$, $x = 0$, and $\lambda = 1$, the left-hand side is $E[\langle Y \rangle_{2,1}] = E[Y^2] + E[Y] = 3$, whereas substituting $d_{k,1}(0)$ in the right-hand side yields $4 \ne 3$ (`Papers.arxiv_2410_09394.theorem_2_13_literal_counterexample`).
- **Repair**: Formalized with `classicDerangementPoly x k` ($d_k(x)$) in `Papers.arxiv_2410_09394.theorem_2_13` and `Papers.arxiv_2410_09394.theorem_2_13_gammaMeasure`.
