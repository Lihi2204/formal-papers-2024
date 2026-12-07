# Superstep Wavefield Propagation (`arXiv:2406.05154v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, discrete time-stepping equivalences, operator splittings, Chebyshev propagator polynomials, superstepping algorithms, causal support bounds, and PDE wave-system discretizations from Tamas Nemeth et al., *Superstep wavefield propagation* (`arXiv:2406.05154v1`).

## Formalization Notes

1. **Appendix E, Equation `eq:appSecondOrderB6` (`Superstepping_main.tex`, lines 1908–1911)**:
   - **Compiled statement**: Following the three-term recurrence $G_{k+1} = G_1 G_k - G_{k-1}$ (`eq:appSecondOrderB5`), Equation `eq:appSecondOrderB6` writes
     $$G_{k+1}^2 - G_{k-2} G_k = I$$
     stating that it follows by induction using `eq:appSecondOrderB5` twice.
   - **Note**: The left-hand term has index $k+1$ instead of $k-1$. Even for the $1 \times 1$ symmetric operator $G_1 = 2I$ at $k = 2$ (where $G_0 = I$, $G_2 = 3I$, $G_3 = 4I$), one obtains $G_3^2 - G_0 G_2 = 16I - 3I = 13I \neq I$. The same discrepancy holds for symmetric positive-definite 1D Dirichlet acoustic operators $G_1 = 2I - \frac{1}{4} L_{2,1}$ (formalized in [`eq_appSecondOrderB6_scalar_counterexample`](Papers/arxiv_2406_05154/Errata.lean) and [`eq_appSecondOrderB6_acoustic1D_counterexample`](Papers/arxiv_2406_05154/Errata.lean)).
   - **Verified repair**: Using `eq:appSecondOrderB5` twice gives the Casorati determinant identity for rescaled Chebyshev polynomials of the second kind:
     $$G_{k-1}^2 - G_{k-2} G_k = I \qquad \text{(equivalently } G_k^2 - G_{k-1} G_{k+1} = I\text{)},$$
     which also matches $\det S(k) = (-G_{k-2}) G_k - (-G_{k-1}) G_{k-1} = I$ from `eq:appSecondOrderB3`. Proved for arbitrary matrices over any ring in [`secondOrderPropOp_sq_sub_mul`](Papers/arxiv_2406_05154/SecondOrder.lean) and [`eq_appSecondOrderB6_repair`](Papers/arxiv_2406_05154/Errata.lean).

## Source & Attribution

- **Title**: *Superstep wavefield propagation*
- **Author(s)**: Tamas Nemeth, Kurt Nihei, Alex Loddoch, Anusha Sekar, Ken Bube, John Washbourne, Luke Decker, Sam Kaplan, Chunling Wu, Andrey Shabelansky, Milad Bader, Ovidiu Cristea, Ziyi Yin
- **Copyright**: Copyright © 2024 Tamas Nemeth, Kurt Nihei, Alex Loddoch, Anusha Sekar, Ken Bube, John Washbourne, Luke Decker, Sam Kaplan, Chunling Wu, Andrey Shabelansky, Milad Bader, Ovidiu Cristea, Ziyi Yin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.05154 (`arXiv:2406.05154v1`); DOI: https://doi.org/10.1016/j.wavemoti.2024.103489; arXiv physics.geo-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, and theorems in `Papers.arxiv_2406_05154` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

- **Formalized mathematical content**: All algebraic, analytical, and algorithmic results across Sections 2–5 and Appendices A–E of `Superstepping_main.tex` (`arXiv:2406.05154v1`), including first-order symplectic-Euler splitting and matrix-exponential error bounds (`eq:fun1`–`eq:fun9`, `eq:alt1`–`eq:alt8`), second-order companion propagators, symplecticity, Chebyshev polynomial representations, reverse-time conjugation, and the Wave Equation Triangle (`eq:fun13`–`eq:fun20`, `eq:appSecondOrder1`–`eq:appSecondOrderB12`, `fig:AppC2`), sparse row-support cut-and-dot superstepping algorithms (`eq:gf1`–`eq:gf8`, `alg:alg1`–`alg:alg3`), causal $\ell^1$ diamond support and virtual-boundary non-reentry truncation (`fig:num2`, `fig:num4`, `fig:num5a`), and the first- and second-order acoustic, $9 \times 9$ Voigt elastic, and $5 \times 5$ VTI acoustic PDE discretizations (Appendices B–E).
- **Numerical benchmarks & architectural remarks**: Empirical runtime/memory sizing figures and 2D Marmousi simulation plots in Sections 4–6 (`fig:num5`–`fig:num7`) are illustrative computational experiments rather than mathematical theorems and are not asserted as formal theorems.

## Module Map

- [`Papers/arxiv_2406_05154.lean`](Papers/arxiv_2406_05154/): root export module re-exporting all submodules.
- [`Papers/arxiv_2406_05154/FirstOrder.lean`](Papers/arxiv_2406_05154/FirstOrder.lean): first-order wave generator `[[0, A], [B, 0]]`, Lie–Trotter triangular split factors, symplectic-Euler trajectory equivalence (`eq:fun1`–`eq:fun9`), nilpotent matrix exponentials, and global $O(n\,\Delta t^2)$ splitting convergence (`eq:alt1`–`eq:alt8`).
- [`Papers/arxiv_2406_05154/SecondOrder.lean`](Papers/arxiv_2406_05154/SecondOrder.lean): elimination to three-level second-order schemes (`eq:fun13`–`eq:fun17`), companion step matrix `S(1) = [[0, I], [-I, G]]`, canonical and weighted symplecticity (`eq:fun19`), rescaled Chebyshev polynomials `G_k = S_k(G)` (`eq:appSecondOrder3`–`eq:appSecondOrderB8`), rotated reverse-time conjugation `S(k)⁻¹ = R S(k) R` (`eq:appSecondOrderB9`–`eq:appSecondOrderB12`), and the Wave Equation Triangle (`fig:AppC2`).
- [`Papers/arxiv_2406_05154/PropagatorAlgorithms.lean`](Papers/arxiv_2406_05154/PropagatorAlgorithms.lean): block propagator matrix decomposition (`eq:gf1`–`eq:gf8`), impulse Green's functions, Huygens superposition, reciprocity, Algorithms 1–3 (`alg:alg1`–`alg:alg3`), $\ell^1$ causal diamond support (`fig:num2`, `fig:num4`), and virtual-boundary PM truncation with Sommerfeld non-reentry (`fig:num5a`).
- [`Papers/arxiv_2406_05154/WaveSystems.lean`](Papers/arxiv_2406_05154/WaveSystems.lean): first-order and second-order acoustic wave systems (Appendices B and E), $9 \times 9$ Voigt elastic system (Appendix C), $5 \times 5$ VTI acoustic system (Appendix D), concrete finite-difference instantiations, and joint non-vacuity witnesses.
- [`Papers/arxiv_2406_05154/Errata.lean`](Papers/arxiv_2406_05154/Errata.lean): explicit counterexamples and verified repair for the index shift in `eq:appSecondOrderB6`.
