# Probabilistic Degenerate $r$-Stirling Numbers of the Second Kind and Probabilistic Degenerate $r$-Bell Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Taekyun Kim and Dae San Kim, *"Probabilistic degenerate $r$-Stirling numbers of the second and probabilistic degenerate $r$-Bell polynomials"* (`arXiv:2405.13323v1`).

## Formalization Notes

The notes below record a formalization discrepancy identified while formalizing Taekyun Kim and Dae San Kim, *"Probabilistic degenerate $r$-Stirling numbers of the second and probabilistic degenerate $r$-Bell polynomials"* (`arXiv:2405.13323v1`).

### 1. Index Typo in Printed Theorem 2.9 and Equation `(26)` (`arXiv:2405.13323v1`, Section 2)

#### Compiled Source Location

- **Version**: `arXiv:2405.13323v1` (`main.tex`, Section 2, Eq. (26) and Theorem 2.9, lines 296–310).

#### Printed Statement vs. Mathematical Identity

In `arXiv:2405.13323v1`, Theorem 2.9 prints the identity
$$\sum_{k=0}^{n} S_{2, \lambda}^{(r, Y)}(n + r, k + r)\, (x)_k = \sum_{i=0}^{n} \sum_{j=i}^{n} S_1(j, i)\, S_{2, \lambda}^Y(n, i)\, (x + r)^i.$$

In the derivation immediately preceding Theorem 2.9 (Eq. (26)), reversing the order of summation in
$$\sum_{i=0}^{\infty} (x + r)^i \sum_{j=i}^{\infty} S_1(j, i) \sum_{n=j}^{\infty} S_{2, \lambda}^Y(n, j) \frac{t^n}{n!}$$
inadvertently replaced the inner summation index $j$ with the outer index $i$ in $S_{2, \lambda}^Y(n, j)$, yielding $S_{2, \lambda}^Y(n, i)$ in place of $S_{2, \lambda}^Y(n, j)$.

The mathematically valid identity (matching $(x + r)_j = \sum_{i=0}^j S_1(j, i)\, (x + r)^i$ substituted into Theorem 2.4) is
$$\sum_{k=0}^{n} S_{2, \lambda}^{(r, Y)}(n + r, k + r)\, (x)_k = \sum_{i=0}^{n} \sum_{j=i}^{n} S_1(j, i)\, S_{2, \lambda}^Y(n, j)\, (x + r)^i.$$

#### Formal Counterexamples and Amended Theorem

All counterexamples below satisfy every standing assumption of `arXiv:2405.13323v1`, including nonzero $\lambda \neq 0$ and $0 \in \mathrm{interior}(\mathrm{dom}(M_Y))$ (`0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)`):

- **Printed right-hand side**: `Papers.arxiv_2405_13323.printedTheorem29RHS` in [`WitnessesAndErrata.lean`](Papers/arxiv_2405_13323/WitnessesAndErrata.lean).
- **Deterministic counterexample (`printed_theorem_2_9_false_dirac`)**: On $(\mathbb{R}, \delta_1)$ with $Y \equiv 1$, $\lambda = 1 \neq 0$, $r = 0$, $x = 2$, and $n = 2$ (where `0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)`), the left-hand side evaluates to
  $$\sum_{k=0}^{2} S_{2, 1}(2, k)\, (2)_k = 0 \cdot 1 + 0 \cdot 2 + 1 \cdot 2 = 2,$$
  whereas the printed right-hand side evaluates to
  $$\sum_{i=0}^{2} \sum_{j=i}^{2} S_1(j, i)\, S_{2, 1}(2, i)\, 2^i = 4 \neq 2.$$
- **Non-degenerate symmetric Bernoulli counterexample (`printed_theorem_2_9_false_bernoulli`)**: On $(\mathbb{R}, P)$ with $Y \sim \mathrm{Bernoulli}(1/2)$ ($\mathrm{Var}(Y) = 1/4 \neq 0$, `0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)`), $\lambda = 2 \neq 0$, $r = 1$, $x = 1$, and $n = 2$, the left-hand side evaluates to $-1/2$ whereas the printed right-hand side evaluates to $1 \neq -1/2$.
- **Amended theorem (`sum_probDegRStirlingSecond_mul_descPochhammer_eq_double_sum`)**: Proved unconditionally in [`MainTheorems.lean`](Papers/arxiv_2405_13323/MainTheorems.lean) under standard Lean axioms.

## Source & Attribution

- **Title**: *Probabilistic degenerate r-Stirling numbers of the second and probabilistic degenerate r-Bell polynomials*
- **Author(s)**: Taekyun Kim and Dae San Kim (arXiv metadata: Taekyunj Kim, Dae San Kim)
- **Copyright**: Copyright © 2024 Taekyun Kim and Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.13323 (`arXiv:2405.13323v1`); arXiv math.NT (submitted 2024-05-21)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Source version**: `arXiv:2405.13323v1` (compiled LaTeX source at `main.tex`).
- **Coverage**: Formalizes all definitions, generating-function identities, explicit summation formulas, recurrences, $Y \equiv 1$ specializations, and basis transformations across Sections 1–2 of `arXiv:2405.13323v1`.
- **Formalization notes & Amended Statement**: Printed Theorem 2.9 and Eq. (26) (Section 2) contain an index typo printing $S_{2, \lambda}^Y(n, i)$ instead of $S_{2, \lambda}^Y(n, j)$. We prove the amended identity `sum_probDegRStirlingSecond_mul_descPochhammer_eq_double_sum` and provide compiling disproofs of the printed formula (`printed_theorem_2_9_false_dirac` and `printed_theorem_2_9_false_bernoulli`) under the paper's full standing assumptions ($\lambda \neq 0$, $0 \in \mathrm{interior}(\mathrm{dom}(M_Y))$, i.e., `0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)`); see `## Formalization Notes`.
- **Intended-Domain Witness**: `exists_probDegRStirling_witness` verifies joint satisfiability of the standing analytic hypothesis `0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)` and parameter separations on a non-degenerate symmetric Bernoulli random variable $Y \sim \mathrm{Bernoulli}(1/2)$ ($\mathrm{Var}(Y) = 1/4 \neq 0$) with $\lambda = 2 \neq 0$ and $r = 1$.

## Module Structure & Source Correspondence

All paper-specific definitions and theorems live in `namespace Papers.arxiv_2405_13323` and are re-exported by [`Papers/arxiv_2405_13323.lean`](Papers/arxiv_2405_13323/).

| Source Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Deterministic degenerate $r$-Stirling & $r$-Bell theory (eqs. `(1)`–`(7)`, `(20)`) | [`PaperLib.Combinatorics.DegenerateRStirling`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/DegenerateRStirling.lean) | `degenerateRStirlingSecondAux`, `degenerateRStirlingSecond`, `degenerateRBellPoly`, `PowerSeries.degExp_one_sub_one_pow_mul_degExp` |
| Degenerate MGF $\mathbb{E}[e_\lambda^Y(t)]$, partial sums $S_k$, i.i.d. product space (eq. `(8)`) | [`AnalyticSetup.lean`](Papers/arxiv_2405_13323/AnalyticSetup.lean) | `degMGF`, `analyticAt_degMGF_zero`, `taylorSeries_degMGF_zero`, `partialSum`, `iidProductMeasure`, `iidCoord`, `exists_iid_copies_of_mem_interior` |
| Section 1–2 definitions & generating series for $S_{2, \lambda}^Y$, $\mathrm{Bel}_{n, \lambda}^Y$, $S_{2, \lambda}^{(r, Y)}$, $\mathrm{Bel}_{n, \lambda}^{(r, Y)}$ (eqs. `(9)`–`(13)`, `(19)`) | [`ProbDegStirling.lean`](Papers/arxiv_2405_13323/ProbDegStirling.lean) | `probDegStirlingSecond`, `probDegBellPoly`, `probDegBellNumber`, `probDegRStirlingSecond`, `probDegRBellPoly`, `probDegRBellNumber` |
| Theorem 2.1 (alternating-difference expectation formula, eq. `(14)`) | [`MainTheorems.lean`](Papers/arxiv_2405_13323/MainTheorems.lean) | `probDegRStirlingSecond_eq_sum_expectation`, `probDegRStirlingSecond_eq_sum_expectation_pi` |
| Theorem 2.2 (Stirling-first convolution formula, eq. `(15)`) | [`MainTheorems.lean`](Papers/arxiv_2405_13323/MainTheorems.lean) | `probDegRStirlingSecond_eq_sum_signedStirlingFirst`, `probDegRStirlingSecond_eq_sum_signedStirlingFirst_pi` |
| Theorem 2.3 (expansion in $S_{2, \lambda}^Y(n, m + k)$, eq. `(16)`) | [`MainTheorems.lean`](Papers/arxiv_2405_13323/MainTheorems.lean) | `probDegRStirlingSecond_eq_sum_probDegStirlingSecond` |
| Theorem 2.4 (falling-Pochhammer basis transformation, eqs. `(17)`–`(18)`) | [`MainTheorems.lean`](Papers/arxiv_2405_13323/MainTheorems.lean) | `sum_probDegRStirlingSecond_mul_descPochhammer` |
| Theorem 2.5 (coefficient expansion of $\mathrm{Bel}_{n, \lambda}^{(r, Y)}(x)$, eq. `(21)`) | [`MainTheorems.lean`](Papers/arxiv_2405_13323/MainTheorems.lean) | `probDegRBellPoly_eq_sum` |
| Theorem 2.6 (binomial convolution with $\mathrm{Bel}_{n - m, \lambda}^Y(x)$, eq. `(22)`) | [`MainTheorems.lean`](Papers/arxiv_2405_13323/MainTheorems.lean) | `probDegRBellPoly_eq_sum_choose_expectation`, `probDegRBellPoly_eq_sum_choose_expectation_pi` |
| Theorem 2.7 (Dobinski-like infinite-series formula, eq. `(23)`) | [`MainTheorems.lean`](Papers/arxiv_2405_13323/MainTheorems.lean) | `hasSum_probDegRBellPoly_dobinski`, `probDegRBellPoly_eq_exp_neg_mul_tsum`, `probDegRBellPoly_eq_exp_neg_mul_tsum_pi` |
| Theorem 2.8 (multiplicative convolution identity, eqs. `(24)`–`(25)`) | [`MainTheorems.lean`](Papers/arxiv_2405_13323/MainTheorems.lean) | `choose_mul_probDegRStirlingSecond_eq_sum` |
| Theorem 2.9 (repaired polynomial basis identity, eq. `(26)`) | [`MainTheorems.lean`](Papers/arxiv_2405_13323/MainTheorems.lean) | `sum_probDegRStirlingSecond_mul_descPochhammer_eq_double_sum` |
| Intended-domain witness & printed Theorem 2.9 disproofs | [`WitnessesAndErrata.lean`](Papers/arxiv_2405_13323/WitnessesAndErrata.lean) | `exists_probDegRStirling_witness`, `printedTheorem29RHS`, `printed_theorem_2_9_false_dirac`, `printed_theorem_2_9_false_bernoulli` |
