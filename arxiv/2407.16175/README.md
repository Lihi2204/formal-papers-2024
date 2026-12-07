# A New Representation of $\alpha$-Bernstein Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jamshid Saeidian and Bahareh Nouri, *"A new Representation of $\alpha$-Bernstein Operators"* (`arXiv:2407.16175v1`, `EtaBasis19112023.tex`).

## Scope

All compiled definitions, examples, remarks, lemmas, propositions, and theorems in `EtaBasis19112023.tex` (`arXiv:2407.16175v1`) are formalized in `namespace Papers.arxiv_2407_16175` and verified solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib` and `PaperLib.Analysis.Approximation.Korovkin`.

One minor index boundary (`n ≥ 3` rather than `n ∈ ℕ` in the monomial recurrence of Theorem 3, since the recursive basis construction begins from order two) is documented with a compiling counterexample at `n = 2` in `## Formalization Notes` and proved in its sharp `n ≥ 3` form.

## Module Structure

- [`Papers/arxiv_2407_16175/RecursiveBasis.lean`](Papers/arxiv_2407_16175/RecursiveBasis.lean): Sections 1–3 — Chen's $\alpha$-Bernstein polynomials and positive linear operators (`alphaBernstein`, `alphaBernsteinOperator`, `alphaBernsteinPosLinearMap`), general order-two and arbitrary-starting-order recursive Bernstein-like bases (`startingBernsteinBasis2`, `bernsteinLikeBasis`, `bernsteinLikeIterFrom`, Lemma 1, Examples 1–2), recursive $\alpha$-Bernstein basis (`alphaStartingBasis`, `alphaRecBasis`, `alphaRecPoly`), equivalence with Chen's formula (Theorem 1), classical Bernstein expansion and banded matrix form (Lemma 2, Remark 1, universal Lemma 3 `recursiveBasis_eq_sum_bernstein` and `bernsteinLikeIterFrom_eq_sum_bernstein`, and Remark 2 `bernsteinLikeIterFrom_eq_sum_bernstein_init` for arbitrary starting order $m_0$), and nonnegativity (with sharpness outside $\alpha \in [0, 1]$), partition of unity, symmetry, and endpoint interpolation (Theorem 2).
- [`Papers/arxiv_2407_16175/MomentsVoronovskaja.lean`](Papers/arxiv_2407_16175/MomentsVoronovskaja.lean): Section 4 (first half) — higher-order monomial recurrence for $n \ge 3$ (`alphaBernsteinOperator_pow_succ_recurrence`, Theorem 3) together with the $n = 2$ counterexample (`alphaBernsteinOperator_pow_succ_recurrence_two_counterexample`), exact zeroth/first/second moments and central moments, Korovkin uniform convergence (`tendsto_alphaBernsteinPosLinearMap`), Voronovskaja's asymptotic theorem (`tendsto_alphaBernsteinPosLinearMap_voronovskaya`), and the Grüss–Voronovskaja theorem on $C^2([0, 1])$ (`tendsto_alphaBernstein_gruss_voronovskaya`, Theorem 4) with a concrete non-vacuity witness.
- [`Papers/arxiv_2407_16175/ShapePreserving.lean`](Papers/arxiv_2407_16175/ShapePreserving.lean): Section 4 (Subsections 4.1–4.2) — monotonicity-preserving function systems (`IsMonotonicityPreservingOn`, Definition 3), Abel-summation characterization (`isMonotonicityPreservingOn_iff_tailBasisSum`, Proposition 1), monotonicity preservation of $\alpha$-Bernstein polynomials and operators (`alphaRecBasis_isMonotonicityPreservingOn`, Proposition 2; `alphaBernsteinOperator_monotoneOn`, Theorem 5) with sharpness outside $[-1, 1]$, and convexity preservation (`IsConvexData`, `alphaRecBasis_linearComb_convexOn`, `alphaBernsteinOperator_convexOn`, Theorem 6) with sharpness for $\alpha < 0$ and a concrete non-vacuity witness.

## Formalization Notes

1. **Index lower bound in the higher-order monomial recurrence (Section 4, Theorem 3, `EtaBasis19112023.tex`, lines 575–599)**:
   - **Compiled claim**: Theorem 3 states the recurrence
     $$\mathcal{B}_n^\alpha(z^{j+1}; z) = \left(1 - \frac{1}{n}\right)^{j+1}\left[(1 - z)\mathcal{B}_{n-1}^\alpha(z^{j+1}; z) + z\sum_{k=0}^{j+1} \binom{j+1}{k}\frac{1}{(n-1)^k}\mathcal{B}_{n-1}^\alpha(z^{j+1-k}; z)\right]$$
     for all $j \in \mathbb{N} \cup \{0\}$, $n \in \mathbb{N}$, $\alpha \in [0, 1]$, and $z \in [0, 1]$.
   - **Note**: The proof expands $F_{n,i}(z) = (1 - z)F_{n-1,i}(z) + z F_{n-1,i-1}(z)$ (Eq. `(2)`), which starts at $n = 3$ from the order-two starting basis. For $n = 1$, $n - 1 = 0$ leaves $1/(n-1)^k$ undefined; for $n = 2$, the formula fails even on the interior of the parameter domain: taking $n = 2$, $j = 1$, $\alpha = 1/2 \in [0, 1]$, and $z = 1/2 \in [0, 1]$ yields $\mathcal{B}_2^{1/2}(t^2; 1/2) = 7/16$ on the left-hand side, whereas the right-hand side evaluates to $3/8$.
   - **Formalization**: `Papers.arxiv_2407_16175.alphaBernsteinOperator_pow_succ_recurrence_two_counterexample` in [`MomentsVoronovskaja.lean`](Papers/arxiv_2407_16175/MomentsVoronovskaja.lean) establishes the explicit counterexample at $n = 2, j = 1, \alpha = 1/2, z = 1/2$, and `Papers.arxiv_2407_16175.alphaBernsteinOperator_pow_succ_recurrence` proves the recurrence under the sharp hypothesis `3 ≤ n`.

## Source & Attribution

- **Title**: *A new Representation of $\alpha$-Bernstein Operators*
- **Author(s)**: Jamshid Saeidian, Bahareh Nouri
- **Copyright**: Copyright © 2024 Jamshid Saeidian, Bahareh Nouri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.16175 (`arXiv:2407.16175v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
