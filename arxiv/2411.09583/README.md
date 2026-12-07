# Formalization of "A Nonuniform Fast Hankel Transform" (`arXiv:2411.09583`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Nonuniform Fast Hankel Transform*
- **Author(s)**: Paul G. Beckman, Michael O’Neil
- **Copyright**: Copyright © 2026 Paul G. Beckman, Michael O’Neil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.09583 (`arXiv:2411.09583v1`); DOI: https://doi.org/10.1137/25m1796758; SIAM Journal on Scientific Computing (Rank #65)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Formalization Notes

During formalization of `arXiv:2411.09583`, seven local mathematical and typographical discrepancies in the compiled LaTeX source were identified, proved false via explicit standard-Lean-axioms counterexamples in `Papers.arxiv_2411_09583`, and repaired so that every downstream analytical bound, algorithm correctness theorem, complexity bound, and PDE/Fourier application holds without `sorry`:

1. **Sign and missing angular phase in `eq:FB-integral` (`src/intro.tex:69-75`, `arXiv:2411.09583`)**:
   - *Compiled statement*: For $f(r, \theta) = f(r)\mathrm{e}^{\mathrm{i}\nu\theta}$ ($\nu \in \mathbb{Z}$), `eq:FB-integral` writes
     $$g(\omega, \alpha) = \frac{1}{4\pi^2} \int_0^\infty f(r)\,r \int_0^{2\pi} \mathrm{e}^{-\mathrm{i}\omega r\cos(\alpha - \theta)}\,\mathrm{e}^{\mathrm{i}\nu\theta}\,\mathrm{d}\theta\,\mathrm{d}r = \frac{\mathrm{i}^\nu}{2\pi}\int_0^\infty f(r)\,r\,J_\nu(\omega r)\,\mathrm{d}r.$$
   - *Discrepancy*: Substituting $\theta = \alpha - \varphi$ gives $\mathrm{e}^{\mathrm{i}\nu\alpha}\int_0^{2\pi} \mathrm{e}^{-\mathrm{i}(\omega r\cos\varphi + \nu\varphi)}\,\mathrm{d}\varphi = 2\pi(-\mathrm{i})^\nu \mathrm{e}^{\mathrm{i}\nu\alpha} J_\nu(\omega r)$, so the prefactor $\mathrm{i}^\nu$ has the opposite sign for odd $\nu$ and omits $\mathrm{e}^{\mathrm{i}\nu\alpha}$.
   - *Formal counterexample & repair*: `Papers.arxiv_2411_09583.fourierPhys2D_angularMode_counterexample` (using `unitDiskAngularModeOne` at $\nu = 1$, $\omega = 1$) and `Papers.arxiv_2411_09583.fourierPhys2D_angularMode_scaled`.

2. **Missing factor $1/2$ in the Wimp coefficient formula (`src/approx.tex:18`, `arXiv:2411.09583`)**:
   - *Compiled statement*: Equation (3.1) prints $C_\ell(x) = \delta_\ell J_{\frac{\nu}{2}+\ell}(x)\,J_{\frac{\nu}{2}-\ell}(x)$ (whereas the proof of Lemma 1 at `src/approx.tex:58` uses $x/2$).
   - *Discrepancy*: With argument $x$ instead of $x/2$, the Chebyshev series converges to $J_\nu(2xy)$ rather than $J_\nu(xy)$.
   - *Formal counterexample & repair*: `Papers.arxiv_2411_09583.erratum_wimp_missing_half_counterexample` (showing `paperApprox18Coeff 0 ℓ 1` sums against $T_{2\ell}(1)$ to $J_0(2) \le 1/3 < 2/3 \le J_0(1)$) and `Real.wimpEvenCoeff`, `Real.wimpOddCoeff`, `Papers.arxiv_2411_09583.wimpCoeff`, `Papers.arxiv_2411_09583.lem_wimp`.

3. **Missing exponent in the Hankel coefficient definition (`src/approx.tex:137`, `arXiv:2411.09583`)**:
   - *Compiled statement*: Prints $a_\ell(\nu) := \frac{(4\nu^2 - 1)(4\nu^2 - 3)\cdots(4\nu^2 - (2\ell - 1)^2)}{\ell!\,8^\ell}$.
   - *Discrepancy*: The second numerator factor is $(4\nu^2 - 3^2) = (4\nu^2 - 9)$ rather than $(4\nu^2 - 3)$, giving incorrect values for $\ell \ge 2$ and invalidating `eq:asy-error` for $M = 1$.
   - *Formal counterexample & repair*: `Papers.arxiv_2411_09583.erratum_hankelCoeff_line137_counterexample` (proving `paperLine137HankelCoeff 0 2 = 3 / 128` against `Real.hankelCoeff 0 2 = 9 / 128` and strict violation of the $M = 1$ bound at $x = 20\pi + \pi/4$) and `Papers.arxiv_2411_09583.eq_asy_error`.

4. **Optimization direction and missing transition constraint in `eq:subdiv-optim` (`src/methods.tex:53-59, 67`, `arXiv:2411.09583`)**:
   - *Compiled statement*: Formulates `SplitIndices` as maximizing $(j - j_0)(k_1 - k) + (j_1 - j)(k - k_0)$ subject to $j_0 \le j \le j_1$, $k_0 \le k \le k_1$, $\omega_j r_k \le z$, whereas line 67 minimizes the same objective over sampled points on $\omega_j r_k \le z$.
   - *Discrepancy*: Maximizing the off-diagonal area objective selects boundary corners $(m - 1, 0)$ and $(0, m - 1)$ and induces linear depth $m - 1$; minimizing without an upper-right transition constraint ($\omega_{j+1} r_{k+1} > z$) selects the degenerate corner $(j_0, k_0)$.
   - *Formal counterexamples & repair*: `Papers.arxiv_2411_09583.erratum_subdiv_optim_argmax_corner`, `Papers.arxiv_2411_09583.erratum_subdiv_optim_argmax_linear_depth`, and `Papers.arxiv_2411_09583.erratum_subdiv_optim_missing_boundary_constraint`; repaired balanced midpoint-and-boundary subdivision `Papers.arxiv_2411_09583.balancedBoundarySplit`, `Papers.arxiv_2411_09583.subdivideBlocks`, and `Papers.arxiv_2411_09583.subdivideBlocks_numLevels_le`.

5. **Column-count typo in Algorithm `Subdivide` (`src/subdiv-algo.tex:11`, `arXiv:2411.09583`)**:
   - *Compiled statement*: Line 11 checks the entry count of $(j + 1 : j_1, k_0 : k)$ using $(j_1 - j)(k_1 - k + 1) > \text{min\_size}$.
   - *Discrepancy*: The range $k_0 : k$ has $k - k_0 + 1$ columns rather than $k_1 - k + 1$.
   - *Formal counterexample & repair*: `Papers.arxiv_2411_09583.erratum_subdiv_algo_col_count_typo` and `Papers.arxiv_2411_09583.balancedBoundarySplit`.

6. **Missing $1/(2\pi)$ factor in `eq:FB-coef` (`src/results.tex:326-328`, `arXiv:2411.09583`)**:
   - *Compiled statement*: Writes $\alpha_{j\ell} = \frac{2}{J_{\ell+1}(\mathrm{j}_{\ell, j})^2} \int_0^{2\pi}\int_0^1 f(r,\theta)\,J_\ell(\mathrm{j}_{\ell, j} r)\,\mathrm{e}^{-\mathrm{i}\ell\theta}\,r\,\mathrm{d}r\,\mathrm{d}\theta$.
   - *Discrepancy*: Integrating $\int_0^{2\pi} \mathrm{e}^{\mathrm{i}(\ell' - \ell)\theta}\,\mathrm{d}\theta = 2\pi\,\delta_{\ell', \ell}$ and $\int_0^1 J_\ell(\mathrm{j}_{|\ell|, j} r)^2 r\,\mathrm{d}r = \frac{1}{2} J_{|\ell|+1}(\mathrm{j}_{|\ell|, j})^2$ yields norm squared $\pi J_{|\ell|+1}(\mathrm{j}_{|\ell|, j})^2$, so the exact prefactor is $1 / (\pi J_{|\ell|+1}(\mathrm{j}_{|\ell|, j})^2)$.
   - *Formal counterexample & repair*: `Papers.arxiv_2411_09583.fourierBesselCoeff_missing_two_pi_counterexample` and `Papers.arxiv_2411_09583.fourierBesselCoeff`, `Papers.arxiv_2411_09583.fourierBesselCoeff_finset`, `Papers.arxiv_2411_09583.helmholtz_forcing_coeff_recovery`.

7. **Normalization and kernel sign mismatch in Section 5.2 quadratures (`src/results.tex:169, 181-185, 194-200`, `arXiv:2411.09583`)**:
   - *Compiled statement*: `eq:radial-fourier` and lines 181–185 define $\hat{f}(\omega) = 2\pi\int_0^1 f(r) J_0(\omega r) r\,\mathrm{d}r \approx 2\pi\sum_{k=1}^m w_k f(r_k) J_0(\omega r_k) r_k$ (evaluating to $\pi$ on $f \equiv 1$ at $\omega = 0$), whereas lines 194–200 reintroduce $(4\pi^2)^{-1}$ and switch $\mathrm{e}^{\mathrm{i}\omega r\cos\theta}$ to $\mathrm{e}^{-\mathrm{i}\omega r\cos\theta}$ (evaluating to $(4\pi)^{-1}$ on $f \equiv 1$ at $\omega = 0$).
   - *Formal counterexample & convergence theorem*: `Papers.arxiv_2411_09583.radial_vs_polar_quadrature_normalization_counterexample`, `Papers.arxiv_2411_09583.polarGaussTrapezoidalApprox_unitDisk_zero`, and `Papers.arxiv_2411_09583.polarGaussTrapezoidalApprox_sub_radial_norm_le`.

---

## Scope and Modeling Choices

This formalization covers the analytical estimates, algorithms, complexity theorems, and Fourier/PDE applications in `arXiv:2411.09583` (`lem:wimp`, `wimpBlockMatVec`, `eq:asymptotic-expansion`, `eq:asy-error`, `hankelAsyBlockMatVec`, `asyNumTerms`, `hankelCrossoverPoint`, `wimpNumTerms`, `subdivideBlocks`, `alg:nufht`, `nufhtEval_error_bounds`, `thm:complexity`, `cor:complexity`, and Section 1 / Section 5 polar Fourier–Hankel identities, worst-case space-frequency maximizer, radial and 2D polar unit-disk quadratures, and finite-mode Dirichlet Helmholtz solver):

- **Domain guards**: `Papers.arxiv_2411_09583.wimpGamma` and `Papers.arxiv_2411_09583.lem_wimp` include the domain conditions `(ν : ℝ) < 2 * L + 2`, `z < 2 * L + 2 - ν`, and `Ω * R < 2 * L + 2 + ν.natAbs` required for $\psi$ in `src/approx.tex:47-51` to be evaluated strictly inside $(0, 1)$, and `Papers.arxiv_2411_09583.polarGaussTrapezoidalApprox` types angular node counts as `t : Fin (M + 1) → ℕ+`.
- **Adaptive subdivision (`balancedBoundarySplit`, `subdivideBlocks`)**: Uses balanced midpoint-and-boundary splitting (consistent with `src/methods.tex:61-63`), proving exact partitioning and the uniform `Nat.clog 2 (min m n) + 1` level bound.
- **Parameter lookup (`hankelCrossoverPoint`, `wimpNumTerms`)**: Constructed from existence/uniqueness (`existsUnique_hankelErrorBound_eq`) and decay to zero (`wimpErrorBound_tendsto_zero`) across all `ν : ℤ` and `ε > 0`.
- **Complexity model (`typeIIINufftOps`, `nufhtTotalOps`, `thm_complexity`, `cor_complexity`)**: Models fine-grid FFT cost via `Fourier.cooleyTukeyFFT1DOps (Nat.clog 2 ⌈p_b⌉)` alongside spreading, deconvolution, local Wimp rank-`(L + 1)` applies, subdivision work, and direct blocks. `thm_complexity` uses `posLog p = max 0 (Real.log p)` for `2 ≤ m, 2 ≤ n`, `thm_complexity_of_one_le_spaceFreq` recovers `Real.log p` for `1 ≤ p`, `nufhtTotalOps_le` handles `1 ≤ m, 1 ≤ n`, and `cor_complexity` assumes `0 < Kp` (witnessed non-vacuous by `cor_complexity_nonvacuous`).
- **Unit-disk quadratures and Dirichlet Helmholtz solver**: `PolarFourierQuadrature.lean` formalizes `radialGaussLegendreApprox` and `polarGaussTrapezoidalApprox`, zero-frequency unit-disk exactness, and quantitative circle-by-circle periodic trapezoidal convergence (`polarGaussTrapezoidalApprox_sub_radial_norm_le`). `HelmholtzSolver.lean` formalizes `C^∞` Fourier–Bessel eigenmodes, homogeneous Dirichlet boundary values, eigenvalues, diagonal Helmholtz solution (`helmholtz_fourierBessel_solution`), and exact coefficient recovery (`helmholtz_forcing_coeff_recovery`) for arbitrary finite `Finset (ℕ × ℤ)` superpositions (while empirical CPU runtime plots and adaptive stopping heuristics in `src/results.tex` are numerical experiments rather than formal theorems).

---

## Repository Structure

### Supporting Reusable Theory (`PaperLib/Analysis/SpecialFunctions/BesselApproximation/`)

1. **`SiegelBound.lean`**: Siegel's exponent function `Real.siegelPsi`, square-root Catalan majorant series and Rayleigh–Kishore sum dominance, Watson's first-zero turning-point monotonicity `Real.strictMonoOn_besselJ_Icc_sqrt`, Siegel's exponential inequalities (`Real.besselJ_mul_pos_of_le_one`, `Real.abs_besselJ_intCast_le_exp_siegelPsi`), and non-vacuity/sharpness witnesses.
2. **`HankelAmplitudeBound.lean`**: Complex Hankel partial sums `Complex.hankelPartialSum`, general `K`-term remainder `Real.hankelRemainder`, contiguous order-shift recurrences, Weber–Watson binomial Taylor remainder, and complex amplitude bounds on `-1/2 < ν ≤ m + 1/2`.
3. **`WimpExpansion.lean`**: Neumann factor `Real.wimpNeumannFactor`, even/odd Wimp Chebyshev–Bessel coefficients (`Real.wimpEvenCoeff`, `Real.wimpOddCoeff`), bilinear Jacobi–Anger expansion `Complex.hasSum_besselJ_bilinear_jacobiAnger`, Chebyshev expansions on `[-1, 1]`, uniform truncation bounds, and sharpness witnesses.
4. **`HankelRemainder.lean`**: Sonin–Pólya energy functional `Real.soninPolyaEnergy`, sub-turning-point bound `|J_ν(x)| ≤ √(2/π)`, zero-term envelope, unrestricted `K`-term remainder bound `Real.abs_hankelRemainder_le` for all `ν > -1/2` and `x > 0`, integer extension `Real.abs_besselJ_sub_hankelCosApprox_bound`, half-integer exactness, and negative half-integer sharpness.

### Paper Modules (`Papers/arxiv_2411_09583/` and `Papers/arxiv_2411_09583.lean`)

1. **`BlockDefs.lean`**: `IndexBlock`, `SplitOutcome`, `SubdivisionResult`, row/column/rectangle disjointness bounds, `spaceFreqProduct`, `totalSpaceFreq`, and `posLog`.
2. **`BalancedSplit.lean`**: Exact boundary searches `findColSplit`/`findRowSplit` and single-box `balancedBoundarySplit` with full structural, halving, disjointness, and area invariants.
3. **`BlockSubdivision.lean`**: Level-indexed `subdivideBlocks` driver, exact partition `subdivideBlocks_exact_partition`, logarithmic depth `subdivideBlocks_numLevels_le`, `min m n` direct-block bound, and space-frequency Hölder inequality (`subdivideBlocks_asy_spaceFreq_holder_posLog`).
4. **`SubdivisionErrata.lean`**: Formal counterexamples (`erratum_subdiv_optim_argmax_corner`, `erratum_subdiv_optim_argmax_linear_depth`, `erratum_subdiv_optim_missing_boundary_constraint`, `erratum_subdiv_algo_col_count_typo`).
5. **`DiscreteHankel.lean`**: `dhtMatrix`, `discreteHankelTransform`, `dhtCoeffs`, block scatter-add decomposition `discreteHankelTransform_eq_sum_blocks`, and `ℓ^∞`/`ℓ^2` error aggregation (`discreteHankelTransform_blockApprox_bounds`).
6. **`WimpLocalExpansion.lean`**: Integer-order `wimpCoeff`/`wimpTruncSum`/`wimpTruncAt`, `lem_wimp` (`eq:loc-error`), convergence `wimpErrorBound_tendsto_zero`, low-rank `C * Tᵀ` factorization `wimpBlockMatVec`, `O((L + 1)(m_b + n_b))` operation count, and witnesses (`erratum_wimp_missing_half_counterexample`, `erratum_wimpGamma_boundary_witness`).
7. **`HankelAsyExpansion.lean`**: Rearranged `hankelAsyApprox`, `eq_asy_error`, `typeIIINudftMatrix`, `hankelAsyBlockMatVec`, parameter choice `asyNumTerms` (`eq:num-asy-terms`), unique crossover `hankelCrossoverPoint`, minimal local order `wimpNumTerms`, `combined_besselJ_approx_lt_eps`, and `erratum_hankelCoeff_line137_counterexample`.
8. **`NUFHTAlgorithm.lean`**: End-to-end `nufhtEval` (`alg:nufht`), uniform `ℓ^∞` and `ℓ^2` accuracy `nufhtEval_error_bounds`, `typeIIINufftOps`, `nufhtTotalOps`, `thm_complexity`, `thm_complexity_of_one_le_spaceFreq`, `cor_complexity`, and `cor_complexity_nonvacuous`.
9. **`PolarFourierQuadrature.lean`**: 2D polar Fourier–Hankel transforms (`fourierPhys2D_polar`, `fourierPhys2D_angularMode_scaled`, `fourierPhys2D_radial_eq_hankelTransform`), `fourierPhys2D_angularMode_counterexample`, `maxAsyArea_maximizer`, `radial_fourier_eq_hankel`, unit-disk indicator transform, Gauss–Legendre and `ℕ+`-guarded polar trapezoidal quadrature formulas (`radialGaussLegendreApprox_unitDisk_zero`, `polarGaussTrapezoidalApprox_unitDisk_zero`, `polarGaussTrapezoidalApprox_sub_radial_norm_le`), and `radial_vs_polar_quadrature_normalization_counterexample`.
10. **`HelmholtzSolver.lean`**: Fourier–Bessel orthogonality (`integral_polar_fourierBessel_ortho`), repaired coefficient extraction (`fourierBesselCoeff`, `fourierBesselCoeff_finset`), `fourierBesselCoeff_missing_two_pi_counterexample`, smooth eigenmodes `unitDiskFourierBesselMode`, `laplacian_unitDiskFourierBesselMode`, `helmholtz_eigenvalue_isDirichletEigenvalue`, `helmholtz_fourierBessel_solution`, and `helmholtz_forcing_coeff_recovery`.
11. **`Papers/arxiv_2411_09583.lean`**: Top-level entry module re-exporting all ten paper modules.
