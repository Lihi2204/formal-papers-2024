# Simple proof that there is no sign problem in Path Integral Monte Carlo simulations of fermions in one dimension

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Siu A. Chin, *"Simple proof that there is no sign problem in Path Integral Monte Carlo simulations of fermions in one dimension"* (`arXiv:2407.01618v1`).

## Source & Attribution

- **Title**: *Simple proof that there is no sign problem in Path Integral Monte Carlo simulations of fermions in one dimension*
- **Author(s)**: Siu A. Chin
- **Copyright**: Copyright © 2024 Siu A. Chin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.01618 (`arXiv:2407.01618v1`); arXiv physics.comp-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2407_01618` and are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

This formalization covers every mathematical definition, derivation, series expansion, and theorem in `main.tex` (`arXiv:2407.01618v1`, Sections 2–7):
- Short-time anti-symmetric free-fermion propagators $G_0(\mathbf{x}', \mathbf{x}; \epsilon)$ and primitive second-order interacting propagators $G_1^{\mathrm{prim}}(V, \mathbf{x}', \mathbf{x}; \epsilon)$ in $d$ spatial dimensions (`Fin N → EuclideanSpace ℝ (Fin d)`) and in one dimension (`Fin N → ℝ`), together with closed-end $k$-bead loop integrands and potential-independence of signs.
- Exact $d$-dimensional two-fermion propagator evaluation, sign characterization $\mathrm{sgn}(G_0(\mathbf{r}_1', \mathbf{r}_2', \mathbf{r}_1, \mathbf{r}_2; \epsilon)) = \mathrm{sgn}((\mathbf{r}_2' - \mathbf{r}_1') \cdot (\mathbf{r}_2 - \mathbf{r}_1))$, non-negativity of 1-bead and 2-bead loops, explicit negative 3-bead closed loops in every dimension $d \ge 2$, and 1D two-fermion closed-loop positivity.
- Mikhailov's mixed-variable exponential determinant expansion $\det(\exp(x_i s_j))_{i,j} = \sum_{n_0 < \dots < n_{N-1}} \bigl(\prod_k n_k!^{-1}\bigr) \det(s_i^{n_j}) \det(x_i^{n_j})$ for $N = 2$, $N = 3$, and general $N$, together with the leading-order Vandermonde product terms and the rescaled $t \to 0$ limit.
- The exact sign formula for the $N$-fermion one-dimensional free propagator for all $\epsilon > 0$, non-negativity of every closed $k$-bead loop integrand (free and interacting), strict positivity of every non-vanishing closed $k$-bead loop integrand in one dimension (`no_sign_problem_1d`), and the permutation-sampling comparison showing that individual sampled permutations yield negative loop weights even in one dimension.

## Module Map

- [`Papers/arxiv_2407_01618.lean`](Papers/arxiv_2407_01618/): Top-level umbrella module re-exporting all submodules.
- [`Papers/arxiv_2407_01618/Defs.lean`](Papers/arxiv_2407_01618/Defs.lean): Propagator and closed-loop definitions in $d$ dimensions and 1D, Vandermonde displacement products, permutation sampling weights, evaluation lemmas, potential sign-independence, and exchange antisymmetry.
- [`Papers/arxiv_2407_01618/TwoFermion.lean`](Papers/arxiv_2407_01618/TwoFermion.lean): Two-fermion propagator sign analysis in $d$ dimensions, explicit negative 3-bead loops for $d \ge 2$, and 1D two-fermion Gaussian factorization and closed-loop positivity.
- [`Papers/arxiv_2407_01618/MikhailovExpansion.lean`](Papers/arxiv_2407_01618/MikhailovExpansion.lean): Mikhailov's series expansion of $\det(\exp(x_i s_j))$ into separated-variable determinants and leading-order Vandermonde asymptotics for $N = 2$, $N = 3$, and general $N$.
- [`Papers/arxiv_2407_01618/NFermionNoSign.lean`](Papers/arxiv_2407_01618/NFermionNoSign.lean): Exact sign of the $N$-fermion 1D propagator, absence of the fermion sign problem for arbitrary $N$ and $k$-bead loops in 1D (free and interacting), non-vacuity sanity check, and permutation-sampling sign-problem counterexamples.
