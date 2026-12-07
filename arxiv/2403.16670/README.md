# Probabilistic bivariate Bell polynomials (`arXiv:2403.16670`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record typographical discrepancies in the compiled source preprint
`main.tex`
(*Probabilistic bivariate Bell polynomials*, Taekyun Kim and Dae San Kim, `arXiv:2403.16670`,
submitted `2024-03-25`), together with compiling Lean counterexamples in
[`Umbrella.lean`](Papers/arxiv_2403_16670/Umbrella.lean).

### 1. Omitted subscript `, r` in the derivation of Eq. (25) (Theorem 2.6)

- **Source location**: `main.tex`, line 301 (Eq. (25)).
- **Printed statement**:
  $$\phi_{m+n, r}^Y(x) = \lim_{y \to 0} \phi_{m+n}^Y\left(\frac{x}{y}, y\right) = \cdots$$
- **Note**: The intermediate polynomial on the right-hand side omits the subscript `, r` on
  $\phi_{m+n, r}^Y(x/y, y)$ (only the `r = 0` bivariate Bell polynomial $\phi_{m+n}^Y$ is
  written, even though Theorem 2.4 is applied inside the limit for general $r \in \mathbb{N}$).
  Note that Theorem 2.6 itself (`main.tex`, lines 308–315) states the correct left-hand side
  $\phi_{m+n, r}^Y(x)$ and is formalized unconditionally as
  `Papers.arxiv_2403_16670.probRBell_add_rBell` using `tendsto_probBivarRBell_div_zero`.
- **Counterexample (`Papers.arxiv_2403_16670.erratum_rBell_limit_missing_sub_ne`)**:
  Taking the constant random variable $Y = 1$ on `(Unit, Measure.dirac ())` with $r = 1$, $m = 0$,
  $n = 1$, $x = 1$, the printed limit evaluates to
  $\lim_{y \to 0} \phi_1^Y(1/y, y) = \phi_1(1) = 1$, whereas $\phi_{1, 1}^Y(1) = B_{1, 1} = 2$.

### 2. Omitted `, r` subscript and multinomial factor in the `Y = 1` remark after Theorem 2.7

- **Source location**: `main.tex`, lines 332–336 (unnumbered remark
  following Theorem 2.7).
- **Printed statement**:
  $$\phi_{m+n}(x) = \sum_{i=0}^n \sum_{k=0}^m \binom{n}{i} x^k \phi_i(x) \frac{1}{k!}
  \sum_{j=k}^m \binom{m}{j} \sum_{l_1+\cdots+l_k=j} r^{m-j} (k+r)^{n-i}
  = \sum_{i=0}^n \sum_{k=0}^m \binom{n}{i} x^k \phi_i(x) {m+r \brace k+r}_r (k+r)^{n-i}.$$
- **Note**:
  1. Both lines omit the subscript `, r` on the left-hand side, writing $\phi_{m+n}(x)$ instead of
     $\phi_{m+n, r}(x)$.
  2. The middle line omits the multinomial coefficient $\binom{j}{l_1, \dots, l_k}$ inside
     the sum over positive integer compositions $l_1 + \cdots + l_k = j$, which is required for
     $\frac{1}{k!} \sum_{l_1+\cdots+l_k=j} \binom{j}{l_1, \dots, l_k} = {j \brace k}$ and hence
     $\sum_{j=k}^m \binom{m}{j} {j \brace k} r^{m-j} = {m+r \brace k+r}_r$.
- **Amended formalization & counterexamples**:
  - `Papers.arxiv_2403_16670.rBellPoly_add_eq_sum_touchardBellPoly` in
    [`BivariateRBell.lean`](Papers/arxiv_2403_16670/BivariateRBell.lean) proves the corrected identity with left-hand side
    $\phi_{m+n, r}(x)$ (`Combinatorics.rBellPoly r (m + n) x`).
  - `Papers.arxiv_2403_16670.erratum_remark_after_thm27_lhs_ne` verifies at $r = 1$, $m = 0$,
    $n = 1$, $x = 1$ that $\phi_{0+1}(1) = 1 \neq 2 = \phi_{0+1, 1}(1)$.
  - `Papers.arxiv_2403_16670.erratum_remark_after_thm27_missing_multinomial_ne` isolates the
    missing multinomial coefficient even when $r = 0$, $m = 2$, $n = 0$, $x = 1$, showing
    that $\phi_{2, 0}(1) = 2$ while the middle expression without $\binom{j}{l_1, \dots, l_k}$
    evaluates to $3/2 \neq 2$.

### 3. Indexing convention note

The source paper indexes i.i.d. copies $1$-based as $(Y_j)_{j \ge 1}$ with partial sums
$S_k = \sum_{j=1}^k Y_j$ ($S_0 = 0$), whereas the Lean formalization indexes sequences `0`-based
over `ℕ` (`Yseq : ℕ → Ω' → ℝ`) with `S_k = ∑ j ∈ Finset.range k, Yseq j` (`S_0 = 0`), and
represents positive-integer compositions $l_1 + \cdots + l_k = j$ ($l_a \ge 1$) via
`(Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter (fun l ↦ ∀ a : Fin k, 1 ≤ l a)`.

## Source & Attribution

- **Title**: *Probabilistic bivariate Bell polynomials*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2024 Taekyun Kim, Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.16670 (`arXiv:2403.16670v1`, v1); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

This Lean 4 formalization covers the mathematical definitions, series expansions, Spivey-type
recurrences, univariate `y → 0` limits, and classical `Y = 1` specializations in
`main.tex`
(`arXiv:2403.16670`, submitted `2024-03-25`). Every formalizable definition, equation, theorem,
and specialization in the compiled source is proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero
megatheorems. Two typographical discrepancies in the source preprint (in Eq. (25) and in the
`Y = 1` remark following Theorem 2.7) are amended in `rBellPoly_add_eq_sum_touchardBellPoly` and
documented with compiling counterexamples in `## Formalization Notes`.

## Canonical Reused Infrastructure

- **Probability & Moment Generating Functions (`Mathlib`)**:
  `ProbabilityTheory.mgf`, `ProbabilityTheory.integrableExpSet`, `ProbabilityTheory.iIndepFun`,
  `ProbabilityTheory.IdentDistrib`, `MeasureTheory.Measure.infinitePi`, `analyticAt_mgf`,
  `iteratedDeriv_mgf_zero`, and `analyticAt_iteratedDeriv_mgf`.
- **Analytic Composition & Combinatorics (`Mathlib`, `TauCeti`, `PaperLib`)**:
  `FormalMultilinearSeries.ofScalars_comp_ofScalars`, `Real.one_add_rpow_hasFPowerSeriesAt_zero`,
  `descPochhammer`, `Finset.piAntidiag`, `Nat.multinomial`, `Nat.rStirlingSecond`,
  `Combinatorics.touchardBellPoly`, and `Combinatorics.rBellPoly`.

## Module Overview

- [`AnalyticCalculus.lean`](Papers/arxiv_2403_16670/AnalyticCalculus.lean): iterated-derivative additivity, general
  product Leibniz rule (`iteratedDeriv_fin_prod`), Taylor composition truncation formula
  (`iteratedDeriv_comp_eq_sum`), `(1 + u)^x` derivatives (`descPochhammer`), positive-part
  multinomial sum (`k! S(n, k)`), and `y → 0` falling-factorial limits.
- [`ProbabilisticStirling.lean`](Papers/arxiv_2403_16670/ProbabilisticStirling.lean): classical bivariate Bell
  (`bivarBell`) and $r$-Bell (`bivarRBell`) polynomials, canonical `infinitePi` i.i.d. copy measure
  (`copyMeasure`) and partial sums (`copyPartialSum`), law-invariance across arbitrary i.i.d.
  sequences, probabilistic Stirling / $r$-Stirling numbers (`probStirlingSecond`,
  `probRStirlingSecond`), univariate probabilistic Bell / $r$-Bell polynomials (`probBell`,
  `probRBell`), `Y = 1` reductions, and MGF mixed-moment derivative identities.
- [`BivariateBell.lean`](Papers/arxiv_2403_16670/BivariateBell.lean): `probBivarBell`, local analyticity and generating
  series (`hasSum_probBivarBell_div_factorial`), closed-form expansion (`probBivarBell_eq_sum`),
  `Y = 1` and `y → 0` limits, bivariate Spivey recurrence (`probBivarBell_add`), and Zheng–Li
  `Y = 1` specialization (`bivarBell_add_eq_zheng_li`).
- [`BivariateRBell.lean`](Papers/arxiv_2403_16670/BivariateRBell.lean): `probBivarRBell`, generating series
  (`hasSum_probBivarRBell_div_factorial`), closed-form expansion (`probBivarRBell_eq_sum`), both
  bivariate $r$-Bell Spivey recurrences (`probBivarRBell_add_rBell`, `probBivarRBell_add_bell`)
  with their `Y = 1` reductions (`bivarRBell_add_eq_zheng_li`, `bivarRBell_add_bivarBell`), both
  univariate $r$-Bell limit recurrences (`probRBell_add_rBell`, `probRBell_add_bell`), and the
  repaired `Y = 1` specialization (`rBellPoly_add_eq_sum_touchardBellPoly`).
- [`Umbrella.lean`](Papers/arxiv_2403_16670/Umbrella.lean): umbrella module exporting all submodules,
  a non-degenerate `{0, 2}` scaled Bernoulli intended-domain witness
  (`exists_probBivarBell_intended_witness`), and compiling counterexamples for `## Formalization Notes`.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Eq. (1), Eq. (2) | `bivarBell_one_right`, `bivarRBell_one_right` | `ProbabilisticStirling` |
| Eq. (7), Eq. (8) & `y → 0` | `bivarBell`, `bivarRBell`, `tendsto_bivarBell_div_zero`, `tendsto_bivarRBell_div_zero` | `ProbabilisticStirling` |
| Eq. (9), Eq. (10) (Zheng–Li) | `bivarBell_add_eq_zheng_li`, `bivarRBell_add_eq_zheng_li` | `BivariateBell`, `BivariateRBell` |
| Eq. (11) (Taylor shift) | `iteratedDeriv_add_nat`, `AnalyticAt.hasFPowerSeriesAt` | `AnalyticCalculus` |
| Eq. (12)–Eq. (15) & `Y = 1` | `probStirlingSecond`, `probBell`, `probRStirlingSecond`, `probRBell`, `*_const_one` | `ProbabilisticStirling` |
| Eq. (16) (generating series) | `probBivarBell`, `hasSum_probBivarBell_div_factorial` | `BivariateBell` |
| Theorem 2.1 (Eq. (17)) & remarks | `probBivarBell_eq_sum`, `probBivarBell_const_one`, `tendsto_probBivarBell_div_zero` | `BivariateBell` |
| Theorem 2.2 (Eq. (18)–Eq. (19)) & `Y = 1` | `probBivarBell_add`, `bivarBell_add`, `bivarBell_add_eq_zheng_li` | `BivariateBell` |
| Eq. (20) (generating series) | `probBivarRBell`, `hasSum_probBivarRBell_div_factorial` | `BivariateRBell` |
| Theorem 2.3 (Eq. (21)) & remarks | `probBivarRBell_eq_sum`, `probBivarRBell_const_one`, `tendsto_probBivarRBell_div_zero` | `BivariateRBell` |
| Theorem 2.4 (Eq. (22)–Eq. (23)) & `Y = 1` | `probBivarRBell_add_rBell`, `bivarRBell_add`, `bivarRBell_add_eq_zheng_li` | `BivariateRBell` |
| Theorem 2.5 (Eq. (24)) & `Y = 1` | `probBivarRBell_add_bell`, `bivarRBell_add_bivarBell` | `BivariateRBell` |
| Theorem 2.6 (Eq. (25)) | `probRBell_add_rBell` | `BivariateRBell` |
| Theorem 2.7 (Eq. (26)) & corrected `Y = 1` | `probRBell_add_bell`, `rBellPoly_add_eq_sum_touchardBellPoly` | `BivariateRBell` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2403_16670
lake exe axioms --module Papers.arxiv_2403_16670
```
