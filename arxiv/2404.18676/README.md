# Exact Symmetry Conservation and Automatic Mesh Refinement in Discrete Initial Boundary Value Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alexander Rothkopf, W. A. Horowitz, and Jan Nordström, *"Exact symmetry conservation and automatic mesh refinement in discrete initial boundary value problems"* (`arXiv:2404.18676`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *Exact symmetry conservation and automatic mesh refinement in discrete initial boundary value problems*
- **Author(s)**: Alexander Rothkopf, W. A. Horowitz, Jan Nordström
- **Copyright**: Copyright © 2024 Alexander Rothkopf, W. A. Horowitz, Jan Nordström (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.18676 (`arXiv:2404.18676v1`); DOI: https://doi.org/10.1016/j.jcp.2024.113686; Journal of Computational Physics 524 (2025) 113686
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized target**: Compiled LaTeX body of `main.tex` (up to `\end{document}` at line 1303, excluding `%`-commented equations).
- **Empirical / numerical benchmark boundary**: Section 4.3 of the source paper reports numerical optimization outputs produced externally with Mathematica 13.2 (`FindMinimum` / `IPOPT` / `NDSolve`) on grids such as $N_\tau = 60, N_\sigma = 48$ at $T = 10^4$, together with fitted empirical convergence slopes ($\beta = 1.89, 2.07$) and diagnostic simulation plots (`fig:IBconfPhit`, `fig:SolutionPhiAndt`, `fig:derivst`, `fig:Convergence`, `fig:physicalsol`, `fig:physicalsolnrg`). Those empirical solver trajectories and regression fits are numerical experiments rather than mathematical theorems; every mathematical definition, analytical theorem, variational identity, discrete Noether conservation theorem, saddle-point gradient-norm equivalence, `L₂` error property, and scaling law appearing in Section 4.3 is formally proved, together with explicit non-degenerate `4 × 3` `SBP121` critical-point witnesses.
- **Discrepancies**: Nine compiled-source statement discrepancies are documented in [Formalization Notes](#formalization-notes) and backed by compiling counterexamples and sharp repairs in [`Errata.lean`](Papers/arxiv_2404_18676/Errata.lean).

## Module Architecture

### Reusable Summation-by-Parts Library (`PaperLib/`)

| Module | Summary |
| :--- | :--- |
| [`PaperLib/NumericalAnalysis/SummationByParts/FiniteDiffSBP.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/SummationByParts/FiniteDiffSBP.lean) | 1D diagonal-norm summation-by-parts operators (`isClosedGrid_uniformGridStep`, `isFSBPOperator_sbp121`, `isFSBPOperator_sbp242` on `CurvilinearTensor`'s `IsClosedGrid`/`IsFSBPOperator`), concrete `SBP121` and `SBP242` weights/stencils/accuracy/kernels, SAT spectral regularization `satDiffLinear` (`Re λ > 0`, lift of physical constant mode to unit eigenvalue, elimination of left $\pi$-mode), and non-triviality/sharpness witnesses. |
| [`PaperLib/NumericalAnalysis/SummationByParts/TensorSAT.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/SummationByParts/TensorSAT.lean) | Multidimensional tensor-product grids (`totVol`), Kronecker-factored quadrature `multiQuadMatrix` and axis differentiators `axisDiffMatrix`, discrete delta/lifting vectors `discreteDelta` / `sliceTimeLift`, multidimensional axis SAT operators `axisSatDiffLinear` with exact SBP-SAT identities and kernel lift, and spatial slice integration `spatialIntegrate`. |
| [`PaperLib/NumericalAnalysis/SummationByParts/SatSpectrum.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/SummationByParts/SatSpectrum.lean) | Spectral characterization of upper-triangular affine block matrices `affineBlockMatrix` (`{1} ∪ σ(B)`), fiber-restriction equivalence between multidimensional `axisSatDiffLinear` and 1D `satDiffLinear`, strict complex spectral positivity (`Re μ > 0`) and invertibility for multidimensional `SBP121`/`SBP242` and their affine block extensions, plus complex non-vacuity and zero-penalty sharpness witnesses. |

### Paper Modules (`Papers/arxiv_2404_18676/`)

All declarations in the modules below live inside `namespace Papers.arxiv_2404_18676` and are re-exported by [`Papers/arxiv_2404_18676.lean`](Papers/arxiv_2404_18676/).

| Module | Source Coverage | Main Content |
| :--- | :--- | :--- |
| [`MetricGeometry.lean`](Papers/arxiv_2404_18676/MetricGeometry.lean) | Sec. 2.1, Sec. 4.1 (`eq:geodesic`, `eq:stdFTaction`, `eq:novelaction`, `eq:fulldetg`) | Minkowski metric `minkowskiMetric`, induced pullback metric `g = JᵀGJ`, Poincaré invariance (`IsLorentzTransform`, `inducedMetric_jacobianMatrix_poincareTransform`), `(1+1)`D determinant/adjugate formulas, large-tension asymptotics, and Fréchet/partial derivatives of `det` and `adj` actions. |
| [`ContinuumIBVP.lean`](Papers/arxiv_2404_18676/ContinuumIBVP.lean) | Sec. 2.1 (`eq:nonrelac`–`eq:varEbnd2`) | Square-root Taylor expansions (`worldlinePointLagrangian_taylor_bound`, `geodesicPointLagrangian_taylor_bound`, `novelSqrt_taylor_bound`), hypercube pullback equivalence via Jacobian change of variables, exact `(d+1)`D first variation with `TauCeti.boxBoundarySum`, fundamental lemma (`eq_zero_on_Icc_of_integral_mul_bump_eq_zero`), Euler–Lagrange necessity, and scalar wave recovery. |
| [`ContinuumNoether.lean`](Papers/arxiv_2404_18676/ContinuumNoether.lean) | Sec. 2.1 (`eq:derivN1`–`eq:defQ`) | Infinitesimal `G`-isometries (`IsInfinitesimalLorentz`), translation and Lorentz symmetry variations, Noether current `noetherCurrent`, on-shell zero divergence `noether_divergence_eq_zero`, slice charge `noetherCharge`, exact conservation `noetherCharge_const_of_boundary_zero`, and a coupled `(1+1)`D traveling-wave solution witness. |
| [`SchwingerKeldyshIBVP.lean`](Papers/arxiv_2404_18676/SchwingerKeldyshIBVP.lean) | Sec. 2.2–2.3, App. A (`eq:novelactionEIVP`–`eq:NoetherChrgDenmodL`, `eq:varEIVP`–`eq:fieldSKderiv`) | Doubled-field Galley / Schwinger–Keldysh IBVP action `novelIBVPAction`, Keldysh mean/difference coordinates, Appendix A connecting conditions (`novelIBVP_temporal_boundary_vanish_of_connecting`), physical limit equivalence, Lagrange-multiplier boundary action with pointwise face recovery, and `Measure.dirac` modified Noether charge pairing. |
| [`DiscreteIBVP.lean`](Papers/arxiv_2404_18676/DiscreteIBVP.lean) | Sec. 3 (`eq:derivapprx`–`eq:discrEBVP`), Sec. 4.3 (`fig:SBP121EValSpec`) | Lexicographic/Horner indexing (`gridIndex2D`), `SBP121` $\pi$-mode analysis, 1D and multidimensional regularized spectral positivity (`axisSatDiffLinear_sbp121_eigenvalue_pos`, `axisSatAffineBlockMatrix_sbp121_eigenvalue_one_and_pos`), discrete Jacobian/induced metric, discrete BVP action `discreteBVPAction`, and exact discrete Poincaré invariance `discreteBVPAction_poincare_invariant`. |
| [`DiscreteNoether.lean`](Papers/arxiv_2404_18676/DiscreteNoether.lean) | Sec. 3 (`eq:NoetherCurDiscr`–`eq:NoetherChargeDiscrLagr`) | Discrete momenta/currents, exact directional variations (`hasDerivAt_discreteBVPAction_X_comp`), time-slice extraction/lifting, `DiscreteIBVPConstraints`, Lagrange-multiplier discrete IBVP action `discreteIBVPLagrangeAction`, modified Noether charge `discreteModifiedNoetherCharge`, and forward/backward slice variations. |
| [`DiscreteNoetherConservation.lean`](Papers/arxiv_2404_18676/DiscreteNoetherConservation.lean) | Sec. 3 (`eq:NoetherCurDiscr`–`eq:NoetherChargeDiscrLagr`) | Exact discrete modified Noether charge conservation (`discreteModifiedNoetherCharge_diff_init_zero`, `discreteModifiedNoetherCharge_const_of_stationary`, `discreteModifiedNoetherCharge_const_sbp121`, `discreteModifiedNoetherCharge_const_sbp242`), interior current divergence `discreteNoetherCurrent_div_eq_zero`, and a non-degenerate `4 × 3` `SBP121` critical-point witness. |
| [`Wave1p1D.lean`](Papers/arxiv_2404_18676/Wave1p1D.lean) | Sec. 4.1 (`eq:fulldetg`–`eq:1p1dnoethcontl`) | `(1+1)`D continuum dynamical time-map action `wave1p1Action`, coupled Euler–Lagrange equations `wave1p1ElOpT`/`wave1p1ElOpPhi`, `c`-rescaled wave-equation specialization, `T → ∞` linear-sheet limit, boundary-freedom theorems, and Noether charge conservation `wave1p1NoetherCharge_const_of_dirichlet`. |
| [`Wave1p1DDiscrete.lean`](Papers/arxiv_2404_18676/Wave1p1DDiscrete.lean) | Sec. 4.2–4.3 (`eq:discrEsim`–`eq:dsicrNoetherl`, `eq:convnrg`) | Discretized `(1+1)`D SBP-SAT action `discrWave1p1IBVPAction`, exact `SBP121`/`SBP242` Noether conservation (`discrWave1p1NoetherCharge_const_of_stationary`), `4 × 3` witness `discrWave1p1_sbp121_witness`, `paperInitialPhi` properties, saddle/gradient-norm global-minimum equivalence, `discreteL2Error`, and conventional-energy vs. Noether-charge time-rescaling theorems. |
| [`Errata.lean`](Papers/arxiv_2404_18676/Errata.lean) | Sec. 2.1, 2.3, 3, 4.1, App. A | Compiling counterexamples and verified repairs for nine compiled-source statement discrepancies (including constant-integrand equivalence `critical_point_equiv_of_const_integrand` vs. non-equivalence for non-constant integrands). |

## Verification

```bash
lake build --no-ansi -q \
  PaperLib.NumericalAnalysis.SummationByParts.FiniteDiffSBP \
  PaperLib.NumericalAnalysis.SummationByParts.TensorSAT \
  PaperLib.NumericalAnalysis.SummationByParts.SatSpectrum \
  'Papers.arxiv_2404_18676'
lake exe runLinter --no-build \
  PaperLib.NumericalAnalysis.SummationByParts.FiniteDiffSBP \
  PaperLib.NumericalAnalysis.SummationByParts.TensorSAT \
  PaperLib.NumericalAnalysis.SummationByParts.SatSpectrum \
  'Papers.arxiv_2404_18676'
lake exe module-system \
  PaperLib.NumericalAnalysis.SummationByParts.FiniteDiffSBP \
  PaperLib.NumericalAnalysis.SummationByParts.TensorSAT \
  PaperLib.NumericalAnalysis.SummationByParts.SatSpectrum \
  'Papers.arxiv_2404_18676'
lake exe axioms --module 'Papers.arxiv_2404_18676'
```

## Formalization Notes

This note records nine mathematical discrepancies observed in the compiled LaTeX source `main.tex` (strictly preceding `\end{document}` at line 1303) of Alexander Rothkopf, W. A. Horowitz, and Jan Nordström, *"Exact symmetry conservation and automatic mesh refinement in discrete initial boundary value problems"* (`arXiv:2404.18676`), together with their Lean 4 repairs and compiling counterexamples in [`Errata.lean`](Papers/arxiv_2404_18676/Errata.lean). Every counterexample satisfies all standing assumptions of the paper.

### Summary

| # | Compiled Source Location | Summary of Discrepancy | Formal Verification (`Errata.lean`) |
| :--- | :--- | :--- | :--- |
| 1 | `eq:geodesicincl` (line 375) | Potential factor prints `V / (2 m c²)` instead of `2 V / m` inside `G₀₀ + ...` | `printedGeodesicIntegrand_discrepancy_witness` (`-1/16 ≠ -1`) |
| 2 | `eq:stdWPaction` IBP (line 399) | Spatial boundary terms print `+` sign and omit prefactor `c` | `printedStdWaveBoundaryTerm_discrepancy_witness` (`-2 ≠ 1`) |
| 3 | `eq:stdFTaction` (line 388) vs. `eq:stdFTactionpconst` (line 411) | Potential sign flips from `- V(φ)` to `+ V(φ)` | `printedStdFieldPlusConst_discrepancy_witness` (`-1 ≠ 1`) |
| 4 | Lines 492 and 499 (`ℰ_BVP` vs. `𝒮_BVP`) | Monotonic integrand squaring does not preserve critical points for non-constant integrands | `critical_point_equiv_of_const_integrand`; `novelSqrtBVPAction_not_equiv_novelSquaredBVPAction_witness` (`0 ≠ -1/36`) |
| 5 | `eq:novelactionEIVPl1` (lines 587, 592–595) | Line 587 prints `∂₀ X₂^μ - ∂₀ X₂^μ`; lines 592–595 swap `sBCL`/`sBCR` for `φ` | `printedNovelIBVPLagrangeAction_connecting_discrepancy_witness` (`0 ≠ 1`); `printedNovelIBVPLagrangeAction_swapped_bc_discrepancy_witness` (`0 ≠ -1`) |
| 6 | Appendix A `eq:tauBCEvarphiIVP` (line 1208) | Duplicates `φ₊` boundary term and omits `φ₋` boundary variation | `printedKeldyshTemporalPhiBoundary_discrepancy_witness` (`-1 ≠ 0`) |
| 7 | `eq:SBP242` (line 674) | Fourth-order `SBP242` matrix entry `(3, 2)` prints `-59/86` instead of `-59/98` | `printedSbp242Diff8_discrepancy_witness` |
| 8 | `eq:regSBP` (line 685 vs. line 689) | Global `H⁻¹ E₀⁰` differs from Kronecker-factored `S₀ = 𝕀 ⊗ … ⊗ h₀⁻¹ e₀⁰ ⊗ … ⊗ 𝕀` | `printedRegSBP_discrepancy_witness` (`8 ≠ 2`, `7/4 ≠ 1/4`) |
| 9 | Lines 826–827 and `eq:bndcnd1p1` (line 847) | `(1+1)`D temporal `δt` and spatial `δφ` boundary variations omit `1 / T` factor | `printed1p1Boundary_discrepancy_witness` (`3/2 ≠ 2`, `1/2 ≠ 1`) |

---

### Detailed Discrepancies

### 1. Geodesic Potential Coefficient (`eq:geodesicincl`, line 375)

- **Printed statement**: `eq:geodesicincl` adds `V(x) / (2 m c²)` to `G₀₀ = c²` inside the world-line square root:
  `(-m c) √((G₀₀ + V(x) / (2 m c²)) (dX⁰/dγ)² + G_ii (dXⁱ/dγ)²)`.
- **Mathematical analysis**: In natural/SI signature `G₀₀ = c²`, matching the non-relativistic Lagrangian `-m c² + (1/2) m ẋ² - V(x)` (`eq:nonrelacderiv`) at `O(V / (m c²))` requires `G₀₀ (1 + 2 V(x) / (m c²)) = c² + 2 V(x) / m`, because `(-m c) √(c² + 2 V / m) = -m c² - V + O(V² / (m c²))`. Adding `V / (2 m c²)` directly to `c²` gives first derivative `-1 / (4 c²)` with respect to `V` at `V = 0` rather than `-1`.
- **Formal repair & counterexample**: `geodesicPointLagrangian` in `ContinuumIBVP.lean` uses `c² + 2 V / m` (`geodesicPointLagrangian_taylor_bound`). In `(3+1)`D flat spacetime at `m = 1, c = 2, td = 1, xd = 0`, `printedGeodesicIntegrand_discrepancy_witness` proves the `V`-derivative of the printed integrand is `-1 / 16`, whereas both `-m c² + nonRelPointLagrangian` and `geodesicPointLagrangian` have `V`-derivative `-1` (`-1 / 16 ≠ -1`).

### 2. Scalar Wave Boundary Variation (`eq:stdWPaction` IBP, line 399)

- **Printed statement**: The integration-by-parts variation of `S^wp` prints `+ (1/c²) (∂₀ φ δφ)|_{t^i}^{t^f} + ∑_j (∂_j φ δφ)|_{x_j^i}^{x_j^f}`, omitting the overall prefactor `c` and printing `+` instead of `-` on the spatial boundary terms.
- **Mathematical analysis**: Varying `∫ d^(d+1)X c (1/(2 c²) (∂₀ φ)² - 1/2 ∑_j (∂_j φ)²)` gives bulk term `∫ d^(d+1)X c (-(1/c² ∂₀² φ - ∑_j ∂_j² φ)) δφ` plus boundary terms `((1/c) ∂₀ φ δφ)|_{t^i}^{t^f} - c ∑_j (∂_j φ δφ)|_{x_j^i}^{x_j^f}`.
- **Formal repair & counterexample**: `hasDerivAt_stdWaveAction` (`ContinuumIBVP.lean`) proves the exact variation using `TauCeti.boxBoundarySum`. On `[0, 1] × [0, 1]` with `d = 1, c = 2, φ(t, x) = x, δφ(t, x) = x`, `printedStdWaveBoundaryTerm_discrepancy_witness` shows the bulk wave operator vanishes identically, the exact action derivative is `-2`, and `printedStdWaveBoundaryTerm` evaluates to `+1` (`-2 ≠ 1`).

### 3. Potential Sign in Standard Field Action (`eq:stdFTaction`, line 388 vs. `eq:stdFTactionpconst`, line 411)

- **Printed statement**: `eq:stdFTaction` defines `S = ∫ √(-det G) (1/2) (G^{μν} ∂_μ φ ∂_ν φ - V(φ))`, whereas `eq:stdFTactionpconst` prints `-T + (1/2) (G^{μν} ∂_μ φ ∂_ν φ + V(φ))` when adding the constant `-T` offset (with the same sign propagated into `eq:stdFTactionbacksqrt` and `eq:novelaction`).
- **Formal repair & counterexample**: `stdFieldLagrangian` follows `eq:stdFTaction` (`(1/2) (dφ · G⁻¹ dφ - V(φ))`, `- V(φ)`), `printedStdFieldPlusConstLagrangian` isolates `eq:stdFTactionpconst` (`+ V(φ)`), and `novelSqrtBVPLagrangian`, `novelSquaredBVPLagrangian`, and `novelSqrt_taylor_bound` retain the paper's `eq:stdFTactionpconst`–`eq:novelactionE` sign convention `(V(φ)/T - 1) det g` (`+ V(φ)`, equivalently replacing `V` with `-V`). `printedStdFieldPlusConst_discrepancy_witness` exhibits `G = diag(1, -1)`, `V(φ) = φ²`, `φ ≡ 1`, `δφ ≡ 1` on `[0, 1]²`, where subtracting `-T √(-det G)` leaves a Lagrangian discrepancy of `+1`, and the first variations of `stdFieldLagrangian` vs. `printedStdFieldPlusConstLagrangian` are `-1` vs. `+1`.

### 4. Monotonic Integrand Squaring and Reparameterization (`ℰ_BVP` vs. `𝒮_BVP`, lines 492 and 499)

- **Printed statement**: Lines 492 and 499 state unconditionally that applying a monotonic transformation to the integrand of a functional does not change the location of its critical point, and conclude that `ℰ_BVP` (`eq:novelactionE`) and `𝒮_BVP` (`eq:novelaction`) share the same critical points.
- **Mathematical analysis**: Composing the integrand with a strictly monotone scalar function `ψ` multiplies the Euler–Lagrange integrand variation by `ψ'(L(x))`. Critical points agree if `L` is constant along the solution (constant-integrand gauge, e.g., when reparameterization gauge fixes the norm of the integrand), whereas for general non-constant `L` the weight `ψ'(L(x))` varies over the domain and shifts critical points.
- **Formal repair & counterexample**:
  - `critical_point_equiv_of_const_integrand` (`Errata.lean`) proves exact critical-point equivalence between the square-root and squared functionals under a constant positive radicand (`F 0 ξ = C > 0`, giving integrand `(-T) √C < 0` for `T > 0`).
  - `not_critical_point_equiv_nonconst_integrand` gives an explicit 1D smooth positive counterexample on `[0, 1]`.
  - `novelSqrtBVPAction_not_equiv_novelSquaredBVPAction_witness` proves directly on `[0, 1] × [0, 1]` with `G = diag(1, -1)`, `T = 1`, `V = 0`, `φ ≡ 0`, and smooth orientation-preserving map `X(τ, σ) = (τ + τ²/2, σ)` (`det J = 1 + τ > 0`) that the variation `δX(τ, σ) = (τ(1-τ)σ(1-σ), 0)` has zero first derivative in `novelSqrtBVPAction` (`0`) and nonzero first derivative `-1 / 36` in `novelSquaredBVPAction` (`0 ≠ -1 / 36`).

### 5. Lagrange-Multiplier Connecting & Spatial Boundary Terms (`eq:novelactionEIVPl1`, lines 587 and 592–595)

- **Printed statement**: In `eq:novelactionEIVPl1`, line 587 prints `γ̃_μ (∂₀ X₂^μ(τ^f, σ⃗) - ∂₀ X₂^μ(τ^f, σ⃗))` instead of `∂₀ X₁^μ - ∂₀ X₂^μ`, and lines 592–595 print `φ_sBCR` on the left boundary `σ_j^i` (`κ_φ^j, ξ_φ^j`) and `φ_sBCL` on the right boundary `σ_j^f` (`κ̃_φ^j, ξ̃_φ^j`).
- **Formal repair & counterexample**: `novelIBVPLagrangeAction` (`SchwingerKeldyshIBVP.lean`) connects `∂₀ X₁^μ - ∂₀ X₂^μ` and matches `φ_sBCL` at `σ_j^i` and `φ_sBCR` at `σ_j^f`. `printedNovelIBVPLagrangeAction_connecting_discrepancy_witness` shows the printed line-587 action is identically independent of `γ̃` (giving derivative `0` vs. `1` when `∂₀ X₁⁰ = 2 ≠ 1 = ∂₀ X₂⁰`), and `printedNovelIBVPLagrangeAction_swapped_bc_discrepancy_witness` exhibits `φ_sBCL = 0`, `φ_sBCR = 1`, `φ(τ, σ) = σ` where the repaired `κ_φ`-derivative is `0` while the printed expression gives `-1` (`0 ≠ -1`).

### 6. Appendix A Temporal `φ` Boundary Variation (`eq:tauBCEvarphiIVP`, line 1208)

- **Printed statement**: Line 1208 prints `[ (∂ E_IBVP / ∂(∂₀ φ₊)) δφ₊ ]_{τ^i}^{τ^f} + [ (∂ E_IBVP / ∂(∂₀ φ₊)) δφ₊ ]_{τ^i}^{τ^f}`, duplicating the `φ₊` boundary term instead of including the `φ₋` term `[ (∂ E_IBVP / ∂(∂₀ φ₋)) δφ₋ ]_{τ^i}^{τ^f}`.
- **Formal repair & counterexample**: `hasDerivAt_novelIBVPAction_keldysh` (`SchwingerKeldyshIBVP.lean`) proves the exact Keldysh boundary sum containing both `δφ₊` and `δφ₋` terms. On `[0, 1]²` with `G = diag(1, -1)`, `T = 1`, `V = 0`, `X₁ = X₂ = id`, `φ₁ = φ₂ = τ`, and causal perturbations `δφ₁ = τ, δφ₂ = 0`, `printedKeldyshTemporalPhiBoundary_discrepancy_witness` proves the exact IBVP boundary variation equals `-1`, whereas the printed duplicated `φ₊` expression vanishes identically (`-1 ≠ 0`).

### 7. Fourth-Order `SBP242` Matrix Entry (`eq:SBP242`, line 674)

- **Printed statement**: Row 4 (0-indexed row `3`), column 3 (0-indexed column `2`) of `d_a^[2,4,2]` in `eq:SBP242` (line 674) is printed as `-59 / 86` instead of `-59 / 98`.
- **Mathematical analysis**: In the diagonal-norm `SBP242` weights `diag(17/48, 59/48, 43/48, 49/48, 1, …)` (`eq:SBP242`), row `2` carries denominator `43` (`59/43 * 1/2 = 59/86` in entry `(2, 3)`), so skew-symmetry of `Q = H D` in the interior requires `(H D)_{3,2} = -(H D)_{2,3} = -59/96`, dividing by `H_{3,3} = 49/48` to yield `D_{3,2} = -59 / 98`.
- **Formal repair & counterexample**: `sbp242Diff` in `PaperLib/NumericalAnalysis/SummationByParts/FiniteDiffSBP.lean` uses `-59 / 98`, satisfying `sbp242Diff_mulVec_one` (`D 1 = 0`) and `sbp242_sbp_eq` (`Q + Qᵀ = E_N`). `printedSbp242Diff8_discrepancy_witness` proves that on `N = 8` nodes, the printed `-59 / 86` violates constant annihilation at row `3` (`59/98 - 59/86 ≠ 0`) and breaks `Q + Qᵀ = E_8` at `(3, 2)` (`-59/688 ≠ 0`).

### 8. Multidimensional SAT Penalty Operator (`eq:regSBP`, line 685 vs. line 689)

- **Printed statement**: Line 685 writes `D̄_a^f f = D_a f + σ₀ H⁻¹ E_a⁰ (f - f_bnd) = D_a f + S_a (f - f_bnd)`, equating the global inverse-quadrature penalty `σ₀ H⁻¹ E_a⁰` with the Kronecker-factored operator `S_a = 𝕀 ⊗ … ⊗ σ₀ h_a⁻¹ e_a⁰ ⊗ … ⊗ 𝕀` defined in line 689.
- **Mathematical analysis**: For an `(d+1)`-dimensional product quadrature `H = h₀ ⊗ … ⊗ h_d`, `H⁻¹ E_a⁰` divides by the full multidimensional cell weight `∏_b (h_b)_{i_b}` instead of the single directional weight `(h_a)_{i_a}`, breaking symmetry/cancellation in the `H`-inner product along transverse axes whenever `(h_b)_{i_b} ≠ 1`.
- **Formal repair & counterexample**: `axisSatDiffLinear` (`TensorSAT.lean`) uses the line-689 Kronecker-factored penalty `axisSatPenalty`, which satisfies the multidimensional SAT identity `transpose_axisSatDiffLinear_mul_multiQuadMatrix`. `printedRegSBP_discrepancy_witness` proves on a `2 × 2` `SBP121` grid (`Δ_τ = 1, Δ_σ = 1/2, σ₀ = 1`) that `(H⁻¹ E₀⁰)_{0,0} = 8 ≠ 2 = (S₀)_{0,0}` and that `(Mᵀ H + H M)_{0,0}` evaluates to `7/4` for the global-`H⁻¹` operator vs. `1/4` for `axisSatDiffLinear`.

### 9. Missing `1 / T` Factor in `(1+1)`D Boundary Variations (lines 826–827 and `eq:bndcnd1p1`, line 847)

- **Printed statement**: The temporal `δt` boundary variation on line 826 prints `[ ṫ + ((φ')² ṫ - φ̇ φ' t') ] δt` (omitting `1 / T` on `(φ')² ṫ - φ̇ φ' t'`), and the spatial `δt` and `δφ` boundary variations on lines 826–827 and in `eq:bndcnd1p1` (line 847) omit the overall factor `1 / T`.
- **Formal repair & counterexample**: `hasDerivAt_wave1p1Action` (`Wave1p1D.lean`) proves the exact `(1+1)`D variation retaining `1 / T` in all field-coupled boundary fluxes (`wave1p1_spatial_boundary_vanish_of_dirichlet_phi`, `wave1p1_spatial_boundary_vanish_of_t_grad_zero`). On `[0, 1] × [0, 1]` at `T = 2`, `X(τ, σ) = (τ, σ)`, `φ(τ, σ) = σ`, `printed1p1Boundary_discrepancy_witness` verifies that both bulk Euler–Lagrange operators vanish identically while the exact `δt = τ` variation is `3 / 2` vs. printed `2` (`3/2 ≠ 2`), and the exact `δφ = σ` variation is `1 / 2` vs. printed `1` (`1/2 ≠ 1`).
