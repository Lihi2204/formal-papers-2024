# A New Approach to Convergence Analysis of Iterative Models with Optimal Error Bounds (`arXiv:2401.02093v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Minh-Phuong Tran, Thanh-Nhan Nguyen,
Thai-Hung Nguyen, Tan-Phuc Nguyen, Tien-Khai Nguyen, Cong-Duy-Nguyen Nguyen, and
Trung-Hieu Huynh, *A new approach to convergence analysis of iterative models with optimal
error bounds* (`arXiv:2401.02093v1`,
`PhuongNhan-2024.tex`), built on `Mathlib` and
`PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging`.

## Formalization Notes

All citations refer to the compiled source
`PhuongNhan-2024.tex` (`arXiv:2401.02093v1`). Seven statement
or witness discrepancies and two minor proof-step discrepancies were identified during
formalization; each is documented below together with a compiling Lean counterexample and the
amended statement in `Papers/arxiv-2401.02093/`.

1. **Picard OUEB index shift — Example 2.5 (`PhuongNhan-2024.tex:179–197`, Picard OUEB formula)**
   - *Statement discrepancy*: Example 2.5 claims $\mathcal{U}_n = \alpha^n$ ($n \in \mathbb{N}$)
     is an optimal upper error bound (OUEB) for the Picard iteration $x_{n+1} = T(x_n)$ when
     $\alpha \in (0, 1)$, writing $\|x_{n+1} - x^*\| = \alpha^n \|x_0 - x^*\|$ for
     $T(x) = \alpha x + (1-\alpha)x^*$. Since $x_1 = T(x_0)$, induction gives
     $\|x_{n+1} - x^*\| = \alpha^{n+1} \|x_0 - x^*\|$; in particular at $n = 0$, every
     $\alpha$-contraction satisfies $\|x_1 - x^*\| \le \alpha \|x_0 - x^*\| < 1 \cdot \|x_0 - x^*\| =
     \alpha^0 \|x_0 - x^*\|$ whenever $x_0 \neq x^*$.
   - *Counterexample*: `Papers.arxiv_2401_02093.FixedPoint.OptimalErrorBounds.not_isPicardOptimalUpperErrorBoundOn_pow`
     (`ExamplesAndErrata.lean`), proved on every nontrivial convex subset $\Omega$.
   - *Repair*: `Papers.arxiv_2401_02093.FixedPoint.OptimalErrorBounds.isPicardOptimalUpperErrorBoundOn_pow_succ`
     establishes the sharp OUEB $\mathcal{U}_n^{\mathrm{Picard}} = \alpha^{n+1}$.

2. **Vanishing-factor exclusion in Theorem 3.1 (`PhuongNhan-2024.tex:270,322,327,331–345`, zero-limit equivalences)**
   - *Statement discrepancy*: The equivalences relating $\lim_{n \to \infty} \mathcal{U}_n^{\mathrm{I}} = 0$
     to divergence of the corresponding parameter series assume without loss of generality that
     $\mathcal{U}_n^{\mathrm{I}} > 0$ (line 331) and divide by $\alpha_1 \alpha_2$ (line 345).
     Whenever some single-step factor $1 - b_k + \alpha_2 b_k(1 - a_k + \alpha_1 a_k)$ vanishes,
     $\mathcal{U}_n^{\mathrm{I}} = 0$ for all $n \ge k$ even if the series converges.
   - *Counterexamples*: `exists_ouebIshikawa_tendsto_zero_summable_of_lt_one`
     ($\alpha_1 = 0, \alpha_2 = 1/2, a_0 = b_0 = 1, a_{k+1} = b_{k+1} = 0$),
     `exists_ouebIshikawa_tendsto_zero_summable_of_alpha2_zero`
     ($\alpha_1 = 1/2, \alpha_2 = 0, a_k = 0, b_0 = 1, b_{k+1} = 0$), and
     `exists_ouebIshikawa_tendsto_zero_summable_of_eq_one`
     ($\alpha_1 = 0, \alpha_2 = 1, a_0 = b_0 = 1, a_{k+1} = b_{k+1} = 0$). All three satisfy
     $0 < \alpha_1 + \alpha_2 < 2$.
   - *Repair*: `tendsto_ouebIshikawa_zero_iff_of_pos`, `tendsto_ouebIshikawa_zero_iff_of_lt_one`,
     and `tendsto_ouebIshikawa_zero_iff_of_eq_one` include factor positivity
     $\forall k,\, 0 < \mathrm{ouebIshikawaFactor}_k$, while `tendsto_ouebIshikawa_zero_iff`
     states the full disjunction including vanishing factors.

3. **Self-mapping failures of the OLEB optimality witnesses — Proofs of Theorem 3.3 (`PhuongNhan-2024.tex:400`) and Theorem 3.5 (`PhuongNhan-2024.tex:493`)**
   - *Formalization note*: The proof of Theorem 3.3 constructs $T_2(x) = -\alpha_2 x + (1 + \alpha_2)x^*$
     and the proof of Theorem 3.5 constructs $T_1(x) = -\alpha_1 x + (1 + \alpha_1)x^*$ and
     $T_2(x) = -\alpha_2 x + (1 + \alpha_2)x^*$. On an arbitrary convex subset
     $\Omega \subseteq \mathbb{X}$ (for example $\Omega = [0, 1]$ with $x^* = 0$, or
     $\Omega = [0, \infty)$ for any $x^* \ge 0$), these affine reflections need not map $\Omega$
     into $\Omega$.
   - *Counterexample*: `not_mapsTo_neg_witness_unitInterval` ($\Omega = [0, 1]$, $x^* = 0$,
     $\alpha = 1/2$, $T(1) = -1/2 \notin [0, 1]$).
   - *Repair*: The theorem statements themselves hold verbatim on every nonempty convex subset
     $\Omega$; `isOptimalLowerErrorBoundOn_ishikawa` and
     `isOptimalLowerErrorBoundOn_modifiedIshikawa` construct valid self-maps on any nontrivial
     convex $\Omega$ via Hahn–Banach segment clamping onto a line segment $[p, q] \subseteq \Omega$
     around $x^* = \frac{1}{2}(p + q)$ (`exists_clamped_line_witness` in `IshikawaOEB.lean`).

4. **Vanishing-factor exclusion in Theorem 3.4 (`PhuongNhan-2024.tex:438`, zero-limit equivalence)**
   - *Statement discrepancy*: The equivalence
     $\lim_{n \to \infty} \mathcal{U}_n^{\mathrm{IM}} = 0 \iff
     (1 - \alpha_1)\sum a_k + (1 - \alpha_2)\sum b_k = +\infty$ likewise omits positivity of the
     step factors $(1 - a_k + \alpha_1 a_k)(1 - b_k + \alpha_2 b_k)$.
   - *Counterexample*: `exists_ouebModIshikawa_tendsto_zero_summable`
     ($\alpha_1 = 0, \alpha_2 = 1/2, a_0 = 1, a_{k+1} = 0, b_k = 0$), where
     $\mathcal{U}_n^{\mathrm{IM}} = 0 \to 0$ while the weighted series sums to $1$.
   - *Repair*: `tendsto_ouebModIshikawa_zero_iff_of_pos` (assuming positive factors) and
     `tendsto_ouebModIshikawa_zero_iff` (full characterization).

5. **Missing $x_0 \neq x^*$ hypothesis in Theorem 4.1 (`PhuongNhan-2024.tex:522,526,540`, necessary-and-sufficient convergence, rate equivalence, and ratio sandwich)**
   - *Statement discrepancy*: Under $\alpha_2 < 1$ and the Ishikawa OLEB positivity assumption of
     Theorem 3.3, the equivalence
     $\lim_{n \to \infty} x_n = x^* \iff \sum_{k=0}^\infty b_k = +\infty$, the two-sided ratio
     estimate $\mathcal{L}_n^{\mathrm{I}} \le \mathcal{R}(x_{n+1}, x_0, x^*) \le
     \mathcal{U}_n^{\mathrm{I}}$, and the logarithmic rate equivalence
     $\log \mathcal{R}^{-1}(x_{n+1}, x_0, x^*) \approx \sum_{k=0}^n b_k$ all require $x_0 \neq x^*$.
     When $x_0 = x^*$, the iterates remain stationary at $x^*$ even for $b_k \equiv 0$, and
     $\mathcal{R}(x_{n+1}, x_0, x^*) = 0 < \mathcal{L}_n^{\mathrm{I}}$, making
     $\mathcal{R}^{-1}$ undefined.
   - *Counterexamples*: `ishikawa_converges_summable_at_fixedPt` and
     `ishikawa_convRatio_eq_zero_at_fixedPt`.
   - *Repair*: `convRatio_ishikawa_between_oleb_oueb`, `tendsto_ishikawa_iff_not_summable`,
     `seqEquiv_log_inv_convRatio_ishikawa`, and `seqEquiv_log_inv_convRatio_ishikawa_of_le`
     explicitly include $x_0 \neq x^*$.

6. **Missing $x_0 \neq x^*$ hypothesis in Theorem 4.3 (`PhuongNhan-2024.tex:573–574,581–582,588–589`, necessary-and-sufficient convergence, rate equivalence, and ratio sandwich)**
   - *Statement discrepancy*: Analogously to Theorem 4.1, the equivalence
     $\sum (a_k + b_k) = +\infty \iff \lim_{n \to \infty} x_n = x^*$, the two-sided ratio
     sandwich, and the logarithmic rate equivalence require $x_0 \neq x^*$.
   - *Counterexamples*: `modifiedIshikawa_converges_summable_at_fixedPt` and
     `modifiedIshikawa_convRatio_eq_zero_at_fixedPt`.
   - *Repair*: `convRatio_modifiedIshikawa_between_oleb_oueb`,
     `tendsto_modifiedIshikawa_iff_not_summable`, and
     `seqEquiv_log_inv_convRatio_modifiedIshikawa` explicitly include $x_0 \neq x^*$.

7. **Missing Ishikawa OLEB positivity and $x_0 \neq x^*$ in Theorem 4.4 (`PhuongNhan-2024.tex:612–613,622–623`, simultaneous convergence equivalence and intermediate implication)**
   - *Statement discrepancy*: The characterization
     $\lim x_n^{\mathrm{I}} = \lim x_n^{\mathrm{IM}} = x^* \iff \sum_{k=0}^\infty b_k = +\infty$
     and the intermediate implication
     $\lim x_n^{\mathrm{I}} = x^* \implies \lim x_n^{\mathrm{IM}} = x^*$
     omit both the lower-bound positivity condition of Theorem 3.3 and $x_0 \neq x^*$. Even
     when $x_0 \neq x^*$ and $\alpha_1, \alpha_2 \in (0, 1)$, both fail when the Theorem 3.3
     positivity condition is violated (e.g., on $\mathbb{R}$ with $T_1(x) = x/2$, $T_2(x) = -x/2$,
     $x_0 = 1$, $x^* = 0$). Note that the second part of Theorem 4.4 (faster convergence of
     $x_n^{\mathrm{IM}}$) holds unconditionally as stated.
   - *Counterexamples*: `exists_ishikawa_and_modifiedIshikawa_tendsto_summable` (for the
     simultaneous convergence equivalence) and
     `exists_ishikawa_tendsto_not_modifiedIshikawa_tendsto` (for the intermediate implication).
   - *Repair*: `tendsto_ishikawa_and_modifiedIshikawa_iff` and
     `tendsto_modifiedIshikawa_of_tendsto_ishikawa` add $x_0 \neq x^*$ and the Ishikawa OLEB
     positivity condition of Theorem 3.3.

### Additional Minor Proof-Step Notes

- **Proof of Lemma 2.7 (`PhuongNhan-2024.tex:236`)**: The intermediate claim
  $\frac{a_k}{1 - a_k u_k} \ge a_k$ fails when $u_k < 0$ and $a_k > 0$ (counterexample:
  `exists_lemma_seri_proof_ineq_false` with $a = 1/2, u = -1$). The statement of Lemma 2.7
  nevertheless holds verbatim for every bounded sequence $(u_k)$ (`summable_div_one_sub_mul_iff`).
- **Proof of Theorem 4.4 (`PhuongNhan-2024.tex:633–634`)**: The intermediate ratio inequality
  writes $\mathcal{R}(x_n^{\mathrm{IM}}, x_n^{\mathrm{I}}, x^*) \le
  \mathcal{U}_n^{\mathrm{IM}} / \mathcal{L}_n^{\mathrm{I}}$ rather than
  $\mathcal{R}(x_{n+1}^{\mathrm{IM}}, x_{n+1}^{\mathrm{I}}, x^*)$, which can fail at $n = 0$
  (`exists_comparison_proof_index_shift_false`). Using $x_{n+1}$ resolves the index shift and
  does not affect the asymptotic faster-convergence conclusion.

## Source & Attribution

- **Title**: *A new approach to convergence analysis of iterative models with optimal error bounds*
- **Author(s)**: Minh-Phuong Tran, Thanh-Nhan Nguyen, Thai-Hung Nguyen, Tan-Phuc Nguyen,
  Tien-Khai Nguyen, Cong-Duy-Nguyen Nguyen, and Trung-Hieu Huynh
- **Copyright**: Copyright © 2024 the author(s), retained under CC BY 4.0.
- **Source**: [arXiv:2401.02093v1](https://arxiv.org/abs/2401.02093v1) (submitted 2024-01-04; staged
  source `PhuongNhan-2024.tex` and `SOURCE_LICENSE.txt`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2401.02093.lean`,
  the modules under `Papers/arxiv-2401.02093/`, and `README.md`) is an
  AI-generated adapted work translating and formalizing the definitions, theorems, proofs, and
  deterministic benchmark examples of `arXiv:2401.02093v1` into Lean 4, including sharp hypothesis
  repairs and compiling counterexamples documented in `## Formalization Notes`. No endorsement by,
  or affiliation with, the original authors or copyright holders is implied.

## Scope and Foundational Assumptions

- **Axioms**: Every declaration in `'Papers.arxiv_2401_02093'` is `sorry`-free and verified in
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms,
  zero external-pillar assumptions, and zero open-conjecture hypotheses.
- **Theoretical Coverage (Sections 2–4)**: Formalizes all definitions, Lemma 2.7, Theorems
  3.1, 3.3–3.5, Theorems 4.1, 4.3–4.4, and Remark 4.2 in arbitrary real normed spaces (without
  requiring completeness once a common fixed point is given). Several theorem statements from the
  preprint omit edge-case hypotheses (vanishing step factors, $x_0 \neq x^*$, or lower-bound
  positivity); the main theorems here incorporate the sharp amended hypotheses and are paired with
  compiling counterexamples in [`ExamplesAndErrata.lean`](Papers/arxiv_2401_02093/ExamplesAndErrata.lean) and
  `## Formalization Notes`.
- **Numerical Section Scope (Section 5)**: Formalizes the deterministic benchmark operators
  `(benchT₁, benchT₂)` on $\Omega = [1/4, 3]$, proves $\mathcal{F}(T_1, T_2) = \{1\}$ and the
  parameter equivalence `cond_antest_iff`, verifies the deterministic parameter family
  $a_n = (n+3)/(2n+3), b_n = 1/5$ (`section5_ishikawa_eq_na`), and verifies all convergence, rate,
  and comparison theorems jointly on the deterministic parameter family
  `section5_benchmark_convergence`. Randomized simulation draws (`rand([0,1])`) and plotted
  figures (Figures 1–9) are not formalized.

## Module Structure

All definitions and theorems reside in `namespace Papers.arxiv_2401_02093.FixedPoint.OptimalErrorBounds`, exported through
[`Papers/arxiv-2401.02093.lean`](Papers/arxiv_2401_02093/).

| Module | Source correspondence (`PhuongNhan-2024.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2401_02093/Defs.lean) | Section 2 (Definitions 2.1–2.4, 2.6; sequence/series equivalences) & Section 3 (Ishikawa / modified Ishikawa iterations) | `IsNonexpansiveWithOn`, `IsContractionWithOn`, `commonFixedPointsOn`, `convRatio`, `ConvergesFaster`, `SeqEquiv`, `SeriesEquiv`, `iterSeq`, `ishikawaStep`, `modifiedIshikawaStep`, `IsOptimalUpperErrorBoundOn`, `IsOptimalLowerErrorBoundOn`, `IsPicardOptimalUpperErrorBoundOn` |
| [`SeriesLemmas.lean`](Papers/arxiv_2401_02093/SeriesLemmas.lean) | Section 2 (Lemma 2.7) & Section 3 (logarithmic bounds) | `summable_div_one_sub_mul_iff`, `seriesEquiv_div_one_sub_mul`, `tendsto_sum_div_one_sub_mul_atTop_iff`, `tendsto_prod_range_one_sub_zero_iff`, `tendsto_prod_range_one_sub_zero_iff_mem_Icc`, `sum_one_sub_le_neg_log_prod_range`, `neg_log_prod_range_le_sum_div` |
| [`IshikawaOEB.lean`](Papers/arxiv_2401_02093/IshikawaOEB.lean) | Section 3 (Theorems 3.1, 3.3, 3.4, 3.5) | `ouebIshikawa`, `isOptimalUpperErrorBoundOn_ishikawa`, `tendsto_ouebIshikawa_zero_iff_of_pos`, `olebIshikawa`, `isOptimalLowerErrorBoundOn_ishikawa`, `tendsto_olebIshikawa_zero_iff`, `ouebModIshikawa`, `isOptimalUpperErrorBoundOn_modifiedIshikawa`, `tendsto_ouebModIshikawa_zero_iff_of_pos`, `olebModIshikawa`, `isOptimalLowerErrorBoundOn_modifiedIshikawa`, `tendsto_olebModIshikawa_zero_iff` |
| [`ConvergenceRates.lean`](Papers/arxiv_2401_02093/ConvergenceRates.lean) | Section 4 (Theorem 4.1, Remark 4.2, Theorem 4.3, Theorem 4.4) | `tendsto_ishikawa_of_lt_one`, `tendsto_ishikawa_of_eq_one`, `tendsto_ishikawa_iff_not_summable`, `seqEquiv_log_inv_convRatio_ishikawa`, `seqEquiv_log_inv_convRatio_ishikawa_of_le`, `tendsto_modifiedIshikawa_of_not_summable`, `tendsto_modifiedIshikawa_iff_not_summable`, `seqEquiv_log_inv_convRatio_modifiedIshikawa`, `tendsto_ishikawa_and_modifiedIshikawa_iff`, `convergesFaster_modifiedIshikawa_ishikawa` |
| [`ExamplesAndErrata.lean`](Papers/arxiv_2401_02093/ExamplesAndErrata.lean) | Example 2.5, Section 5 (benchmark operators and parameter families), & counterexamples | `isPicardOptimalUpperErrorBoundOn_pow_succ`, `not_isPicardOptimalUpperErrorBoundOn_pow`, `benchOmega`, `benchT₁`, `benchT₂`, `isNonexpansiveWithOn_benchT₁`, `isNonexpansiveWithOn_benchT₂`, `fixedPointsOn_benchT₁`, `commonFixedPointsOn_benchT₁_benchT₂`, `cond_antest_iff`, `section5_benchmark_convergence`, `section5_ishikawa_eq_na`, and counterexamples for all 7 items in `## Formalization Notes` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib
lake exe axioms --module 'Papers.arxiv_2401_02093'
```
