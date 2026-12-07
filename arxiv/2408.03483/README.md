# High-order Tensor-Train Finite Volume Method for Shallow Water Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mustafa Engin Danis, Duc P. Truong, Derek DeSantis, Mark Petersen,
Kim Ø. Rasmussen, and Boian S. Alexandrov, *High-order Tensor-Train Finite Volume Method for
Shallow Water Equations* (`arXiv:2408.03483v1`).

## Scope

All mathematical definitions, governing equations, spectral properties, finite-volume conservation
identities, two-step high-order reconstructions (`Upwind3`, `Upwind5`, `WENO5`), tensor-train
rounding/cross-interpolation/reciprocal algorithms, tensorized finite-volume and SSP-RK3 schemes,
nondimensionalization equivalences, and analytical/manufactured test-case solutions from
Sections 2–5 and the Appendix of `arXiv:2408.03483v1` are formalized and proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
Empirical runtime speedup measurements and numerical grid-refinement error plots reported in the
figures of Section 5 are experimental observations outside deductive proof scope.

## Module Map

- [`ShallowWater.lean`](Papers/arxiv_2408_03483/ShallowWater.lean): Section 2.1 — conservative 2D balance laws, linear and
  nonlinear Shallow Water Equations, exact Fréchet flux Jacobians, characteristic polynomials and
  maximum wave speeds, linear SWE energy conservation, and nonlinear lake-at-rest equilibrium.
- [`FiniteVolumeNondim.lean`](Papers/arxiv_2408_03483/FiniteVolumeNondim.lean): Sections 2.2, 2.4, and Appendix — 2D cell
  averages, exact Gauss–Green semi-discrete conservation, quadrature-integrated local Lax–Friedrichs
  fluxes, discrete telescoping and periodic conservation, dimensional/nondimensional field maps,
  residual scaling identities, and benchmark reference scales (Table 2).
- [`Reconstruction.lean`](Papers/arxiv_2408_03483/Reconstruction.lean): Section 2.3 and Figure 1 — Step 1 and Step 2
  dimension-by-dimension `Upwind3`, `Upwind5`, and `WENO5` reconstructions, Jiang–Shu smoothness
  indicators as exact $L^2$ derivative integrals, 2- and 3-point Gauss–Legendre quadrature,
  Shi–Hu–Shu midpoint weight splitting, polynomial reproduction of degrees 2 and 4, and
  comparison between printed rational convergents and exact $\mathbb{Q}(\sqrt{3})/\mathbb{Q}(\sqrt{15})$
  algebraic weights.
- [`TensorTrainCore.lean`](Papers/arxiv_2408_03483/TensorTrainCore.lean): Sections 3.1–3.3 and Section 4.2 Algorithm 1 —
  multi-dimensional TT representation with approximation error, linear-in-$d$ storage complexity,
  2D TT–matrix correspondence, Hadamard product, 2D RQ–SVD rounding with Frobenius singular-value
  tail bounds and Eckart–Young optimality, 2D skeleton/CUR cross interpolation, and the
  Taylor-series TT reciprocal iteration with geometric convergence and rounding perturbation bounds.
- [`TensorizedScheme.lean`](Papers/arxiv_2408_03483/TensorizedScheme.lean): Section 4 — periodic shift matrices and mode-wise
  TT shift operators, equivalence between loop-index and full-tensor/TT finite-volume operators,
  linear and nonlinear TT local Lax–Friedrichs fluxes, core-only TT `Upwind3`/`Upwind5`
  reconstruction commutation and exactness, TT-WENO cross-interpolation stencils and reshaping
  equivalences (Algorithms 2 and 3), dynamic clipped truncation tolerance $\varepsilon_{TT}^u$, and
  3-stage TT-SSP-RK3 time integration.
- [`Benchmarks.lean`](Papers/arxiv_2408_03483/Benchmarks.lean): Section 5 and Table 1 — standing nondimensional parameters,
  test-case tuning records, exact classical solution proofs, periodicity/boundary conditions,
  grid-independent TT rank bounds, and Algorithm 1 geometric convergence for the Coastal Kelvin Wave,
  Inertia-Gravity Wave, Barotropic Tide, and Nonlinear Manufactured Solution benchmarks.

## Formalization Notes

1. **Rational Continued-Fraction Convergents in Step 2 Reconstruction Matrices and Weights
   (`arXiv:2408.03483v1`, Section 2.3.2, `text.tex`, lines 244–291)**

   - **Manuscript display**: In Section 2.3.2 ("Step 2: 'De-cell' averaging in $y$"), the
     irrational entries of the Gauss–Legendre node reconstruction matrices $C^{m=1}, C^{m=2}$ for
     `Upwind3` (which lie in $\mathbb{Q}(\sqrt{3})$) and of $C^{m=1}, C^{m=3}$ and the Shi–Hu–Shu
     linear weights $\gamma_{m=1}^{(r)}, \gamma_{m=3}^{(r)}$ for `Upwind5`/`WENO5` (which lie in
     $\mathbb{Q}(\sqrt{15})$) are printed as 6-digit continued-fraction rational convergents:
     - `Upwind3` ($m = 1, 2$): $808/627 \approx 1 + \frac{1}{2\sqrt{3}}$,
       $390/1351 \approx \frac{1}{2\sqrt{3}}$, and $961/1351 \approx 1 - \frac{1}{2\sqrt{3}}$.
     - `Upwind5`/`WENO5` ($m = 1, 3$): $4725/2927$, $-2051/2438$, $249/1097$, $-467/2913$,
       $366/517$, $2209/4883$ (while the central entry $(C^{m=1})_{1,1} = 14/15$, the midpoint
       matrix $C^{m=2}$, $\gamma_{m=1}^{(1)} = \gamma_{m=3}^{(1)} = 403/655$, $\gamma_{m=2}^\pm$,
       and $\sigma^\pm$ are exact), and $882/6305 \approx \frac{126}{655} - \frac{71\sqrt{15}}{5240}$,
       $463/1891 \approx \frac{126}{655} + \frac{71\sqrt{15}}{5240}$.
   - **Note**: Because the irrational entries are replaced by rational convergents, the
     printed tables do not reproduce constant states $u \equiv 1$ exactly: for `Upwind3` at
     quadrature node $m = 1$, the printed table evaluates on cell averages of $u \equiv 1$ to
     $1694155/1694154 \ne 1$ (and similarly for `Upwind5`).
   - **Formalization**: Both the printed rational tables (`upwind3PrintedC`, `upwind5PrintedC`,
     `upwind5PrintedGamma`) with compiling constant-state non-reproduction witnesses
     (`upwind3PrintedStep2_const_eq`, `upwind3PrintedStep2_const_ne_one`,
     `upwind5PrintedStep2_const_ne_one`) and entrywise $< 2 \times 10^{-6}$ proximity bounds, as
     well as the exact algebraic tables over $\mathbb{Q}(\sqrt{3})$ and $\mathbb{Q}(\sqrt{15})$
     (`upwind3ExactC`, `upwind5ExactC`, `upwind5ExactGammaLeft`, `upwind5ExactGammaRight`) with
     exact polynomial reproduction (`upwind3Step2_poly_exact`, `upwind5Step2_poly_exact`), are
     formalized in [`Reconstruction.lean`](Papers/arxiv_2408_03483/Reconstruction.lean).

2. **Two-Mode Coastal Kelvin Wave Wavenumber Typo (`arXiv:2408.03483v1`, Section 5.1,
   `text.tex`, lines 624–629)**

   - **Manuscript display**: In the displayed formulas for $\eta$ and $v$ in Section 5.1, the
     second sine term prints $k_y^{(1)}(y + ct)$ in place of $k_y^{(2)}(y + ct)$ even though
     line 629 defines $k_y^{(1)} = k_y^{(2)} / 2 = 2\pi / L$.
   - **Formalization**: Both the intended two-mode wave (`coastalKelvinTwoModeWave`,
     `coastalKelvinTwoModeField`) and the literal printed waveform (`coastalKelvinPrintedWave`,
     `coastalKelvinPrintedField`) are formalized and proved to be exact classical solutions of the
     linear SWEs in [`Benchmarks.lean`](Papers/arxiv_2408_03483/Benchmarks.lean).

## Source & Attribution

- **Title**: *High-order Tensor-Train Finite Volume Method for Shallow Water Equations*
- **Author(s)**: Mustafa Engin Danis, Duc P. Truong, Derek DeSantis, Mark Petersen, Kim Ø. Rasmussen, Boian S. Alexandrov
- **Copyright**: Copyright © 2024 Mustafa Engin Danis, Duc P. Truong, Derek DeSantis, Mark Petersen, Kim Ø. Rasmussen, Boian S. Alexandrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.03483 (`arXiv:2408.03483v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
