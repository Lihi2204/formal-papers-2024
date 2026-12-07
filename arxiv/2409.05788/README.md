# A Refinement of the Multinomial Distribution with Application

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Andrew V. Sills, *A Refinement of the Multinomial Distribution with Application* (`arXiv:2409.05788`, `main.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Joint Marginal PMF of $(Y_j, I)$ for $k \ge 3$ (Section 2.4, Eq. (2.7))

- **Source location**: `main.tex`, Section 2.4, Eq. (2.7) (`arXiv:2409.05788`).
- **Note**: For $1 \le j \le k$, the paper states that the joint probability mass function of $(Y_j, I)$ is
  $$P(Y_j = y_j, I = i) = \mathrm{inv}(y_j, n - y_j; i)\, p_j^{y_j} (1 - p_j)^{n - y_j}$$
  for $0 \le y_j \le n$ and $0 \le i \le \lfloor n^2 / 4 \rfloor$, and $0$ otherwise. While $Y_j \sim \mathrm{Bin}(n, p_j)$ holds for every $k$, collapsing the remaining $k - 1$ categories into a single complement category merges distinct outcomes $\{1, \dots, k\} \setminus \{j\}$ and ignores inversions occurring among those $n - y_j$ trials whenever $k \ge 3$. Consequently, the formula holds for $k = 2$, but fails for $k \ge 3$.
- **Counterexample**: Take $n = 3$, $k = 3$, uniform probabilities $p = (1/3, 1/3, 1/3)$, $j = 0$ (corresponding to outcome $1$), $y_0 = 1$, and $i = 0$. The weak $3$-compositions of $3$ with $y_0 = 1$ are $(1, 0, 2)$, $(1, 1, 1)$, and $(1, 2, 0)$, each having $\mathrm{inv}(y_0, y_1, y_2; 0) = 1$ and probability weight $(1/3)^3 = 1/27$, so
  $$P(Y_0 = 1, I = 0) = 3 \cdot \frac{1}{27} = \frac{1}{9},$$
  whereas Eq. (2.7) gives $\mathrm{inv}(1, 2; 0)\, (1/3)^1 (2/3)^2 = 1 \cdot \frac{1}{3} \cdot \frac{4}{9} = \frac{4}{27} \ne \frac{1}{9}$.
  Formalized in [`Papers.arxiv_2409_05788.jointMarginal_eq_380_counterexample`](Papers/arxiv_2409_05788/Distribution.lean).
- **Amended statements**:
  - For general $k$,
    $$P(Y_j = m, I = i) = \sum_{\substack{y \in \mathscr{C}_k(n) \\ y_j = m}} \mathrm{inv}(y_1, \dots, y_k; i) \prod_{r=1}^k p_r^{y_r},$$
    proved in [`Papers.arxiv_2409_05788.jointMarginal_eq_sum`](Papers/arxiv_2409_05788/Distribution.lean).
  - For $k = 2$ and $0 \le m \le n$, Eq. (2.7) holds exactly:
    $$P(Y_j = m, I = i) = \mathrm{inv}(m, n - m; i)\, p_j^m (1 - p_j)^{n - m},$$
    proved in [`Papers.arxiv_2409_05788.jointMarginal_eq_of_k_eq_two`](Papers/arxiv_2409_05788/Distribution.lean).

## Source & Attribution

- **Title**: *A refinement of the multinomial distribution with application*
- **Author(s)**: Andrew V. Sills
- **Copyright**: Copyright © 2024 Andrew V. Sills (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.05788 (`arXiv:2409.05788v1`); DOI: https://doi.org/10.1007/978-3-031-69706-7_9; In: Wanduku, D., Zheng, S., Zhou, H., Chen, Z., Sills, A., Agyingi, E. (eds) Applied Mathematical Analysis and Computations I. SGMC 2021. Springer Proceedings in Mathematics & Statistics, vol 471. Springer, Cham.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all definitions, lemmas, propositions, theorems, examples, and proofs across Sections 1–6 and Appendix A of `main.tex` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Convexity.StdSimplex`, `TauCeti.Probability.multinomialMeasure`, `Finset.piAntidiag`, `Nat.multinomial`, `Finset.inversions`, `QAnalogue.qBinom`, `QAnalogue.qPochhammer`, `PMF`).
- **Conjectured asymptotic normality (Section 4.1, Eq. (4.3))**: Section 4.1 notes numerically (based on Mathematica plots) a conjectured normal limit for $(I - \mu)/\sigma$ as $n \to \infty$ with $k$ fixed; this is explicitly presented by the author as a conjecture rather than a theorem and is not proved as a theorem, while its exact mean $\mu$ (Eq. (4.4)) and variance $\sigma^2$ (Eq. (4.5)) are proved unconditionally in `uniform_expectedInv_eq` and `uniform_varianceInv_eq`.
- **Source note (`## Formalization Notes`)**: Section 2.4, Eq. (2.7) is verified for $k = 2$ (`jointMarginal_eq_of_k_eq_two`), corrected for general $k$ (`jointMarginal_eq_sum`), and refuted for $k = 3$ via an explicit counterexample (`jointMarginal_eq_380_counterexample`). See `## Formalization Notes`.

## Module Overview

- [`Papers/arxiv_2409_05788.lean`](Papers/arxiv_2409_05788/): top-level module importing all four submodules.
- [`QMultinomial.lean`](Papers/arxiv_2409_05788/QMultinomial.lean): weak $k$-compositions $\mathscr{C}_k(n)$ and cardinality $\binom{n+k-1}{k-1}$ (Section 1), maximum inversion count $\sum_{i < j} y_i y_j$ (Section 1) and uniform upper bound $\lfloor (k-1)n^2/(2k) \rfloor$ (Section 2.2, Remark 2.1), Gaussian $q$-multinomial coefficients, $q$-Pochhammer identity, degree/monicity (Section 1, Eq. (1.2)), and Farsi's noncommutative $q$-multinomial theorem (Section 2.3, Eqs. (2.2) and (2.3)).
- [`Inversions.lean`](Papers/arxiv_2409_05788/Inversions.lean): multiset permutation inversion counts $\mathrm{inv}(y_1, \dots, y_k; i)$, MacMahon's generating function (Section 1, Eq. (1.3)), total count $\sum_i \mathrm{inv}(y; i) = \binom{n}{y}$ (Section 1, Eq. (1.4)), uniqueness at $i = 0$ and $i = \sum_{r < s} y_r y_s$, Farsi–MacMahon expansion (Section 2.3, Eq. (2.6)), and the $n = k = 3$ $(1,1,1)$ table entry (Section 2.2, Table 2).
- [`Distribution.lean`](Papers/arxiv_2409_05788/Distribution.lean): joint PMF and probability measure of $(\mathbf{Y}, I)$ (Section 2.2, Eq. (2.1)), coordinate marginals $\mathbf{Y} \sim \mathrm{Mult}(n; p)$ and $Y_j \sim \mathrm{Bin}(n, p_j)$ (Section 2.4), general and $k = 2$ joint marginals $P(Y_j = y_j, I = i)$ together with the $k = 3$ counterexample to Section 2.4, Eq. (2.7), marginal PMF of $I$ and $P(I = 0) = \binom{n+k-1}{n}/k^n$ (Section 4.1, Eqs. (4.1) and (4.2)), conditional PMF and conditional expectation of $I \mid \mathbf{Y}$ (Section 5, Eqs. (5.1) and (5.2)), and the normalized homogeneity index $H$ with the 60-roll fair-die application (Section 6, Eqs. (6.1) and (6.2), and the unnumbered display for $H$).
- [`Moments.lean`](Papers/arxiv_2409_05788/Moments.lean): $q$-polynomial derivative evaluations at $q = 1$ (Appendix A, Eqs. (A.9) and (A.10)), power sums of inversion counts in both strict and weak-inequality forms and their $k = 2, 3$ specializations (Section 3, Lemma 3.1 and Eqs. (3.1)–(3.4)), exact formulas for $E(I)$, $E(I^2)$, and $V(I)$ (Section 4.2, Theorem 4.1 and Eqs. (4.6)–(4.8)), equiprobable mean and variance (Section 4.1, Eqs. (4.4) and (4.5)), and series bridges to `refinedMultinomialPMF` and `invMarginalPMF`.
