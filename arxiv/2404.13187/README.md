# Casimir Effect of a Rough Membrane in an Aether-Like Lorentz-Violating Scenario (`arXiv:2404.13187v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Byron Droguett and Claudio Bórquez, *"Casimir effect of a rough membrane in an Aether-like Lorentz-violating scenario"*.

## Source & Attribution

- **Title**: *Casimir effect of a rough membrane in an Aether-like Lorentz-violating scenario*
- **Author(s)**: Byron Droguett, Claudio Bórquez
- **Copyright**: Copyright © 2024 Byron Droguett, Claudio Bórquez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.13187 (`arXiv:2404.13187v3`); DOI: https://doi.org/10.1142/S0217751X24500982; Int. J. Mod. Phys. A **39**, no. 24, 2450098 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2404.13187v3` (compiled `main.tex`).
- **Namespace**: All paper-specific declarations reside strictly inside `namespace Papers.arxiv_2404_13187`.
- **Scope notes**: All analytical definitions, differential-geometric coordinate transformations, spectral regularizations, infinite-length energy density limits, force differentiations, Taylor remainder bounds, Matsubara finite-temperature resummations, and temperature monotonicity results from Sections 2–4 are formalized. Numerical plots in Figures 1–3 are represented via explicit physical parameter witnesses (`casimirForce_fig1_witness`, `finiteTempCasimir_fig23_witness`) evaluating the analytical formulas rather than numerical curve-plotting. Four statement discrepancies identified in `arXiv:2404.13187v3` are documented with concrete counterexamples and operator-consistent repairs in [Formalization Notes](#formalization-notes); in those places both the paper's expressions (`*Paper`) and the consistent expressions (`*Corr` / `*Exact`) are formalized.

## Module Map

| Module | Contents & Source Coverage |
| :--- | :--- |
| [`Papers.arxiv_2404_13187`](Papers/arxiv_2404_13187/) | Root export module re-exporting all six formalization modules |
| [`MembraneAndKleinGordon`](Papers/arxiv_2404_13187/MembraneAndKleinGordon.lean) | Section 2, Eqs. (2.1)–(2.9): `(+, -, -)` Minkowski signature, orthogonal unit aether vectors, modified Klein–Gordon Lagrangian/operator, rough membrane flattening bijection, first fundamental form, exact coordinate Laplace–Beltrami operator, second-order roughness potential, and Taylor remainder bound |
| [`SpectrumAndPerturbation`](Papers/arxiv_2404_13187/SpectrumAndPerturbation.lean) | Section 2, Eqs. (2.10)–(2.17) and Section 3 `r₁, r₂` decomposition: normalized Dirichlet sine modes on `[0, 1]^2`, $L^2((0,1)^2)$ orthonormality, zeroth-order parallel/perpendicular eigenvalues, exact vs. averaged first-order Rayleigh–Schrödinger shifts, and total eigenvalue factorizations |
| [`ZeroTempCasimir`](Papers/arxiv_2404_13187/ZeroTempCasimir.lean) | Section 3, Eqs. (3.1)–(3.9): spatial spectral zeta series and analytic continuation via `NumberTheory.rectEpsteinQuadrantZetaCont`, Mellin representation, Poisson-summation integrand, regularized Casimir energy at `s = -1/2`, and infinite-length `L → ∞` energy density limits |
| [`CasimirForceAndPeriodic`](Papers/arxiv_2404_13187/CasimirForceAndPeriodic.lean) | Section 3, Eqs. (3.10)–(3.14) and Fig. 1: parallel/perpendicular Casimir force densities `F_C = -∂_a E_C`, periodic cosine roughness moments, second-order Taylor expansions in `(σ₁, σ₂)` with cubic remainder bounds, attractive negativity, magnitude orderings, and Fig. 1 witness |
| [`FiniteTempCasimir`](Papers/arxiv_2404_13187/FiniteTempCasimir.lean) | Section 4, Eqs. (4.1)–(4.10) and Figs. 2–3: Matsubara Euclidean-time quantization, heat kernel and Poisson resummation, zero-mode and positive-mode thermal zeta parts, `s = 0` derivative `ζ'_O(0)`, finite-temperature Casimir energy `E_C = (-1/2) ∂_ξ ζ'_O(0)`, thermal monotonicity, and Figs. 2–3 witness |
| [`ErrataCounterexamples`](Papers/arxiv_2404_13187/ErrataCounterexamples.lean) | Concrete physical counterexamples under all standing hypotheses and sharp repairs for the four discrepancies in `arXiv:2404.13187v3` |
| [`RectangularEpsteinZeta`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/LFunctions/RectangularEpsteinZeta.lean) | Shared `PaperLib` library (`namespace NumberTheory`): rectangular 2D Epstein lattice and quadrant zeta functions, Jacobi theta modular symmetry, quadrant Poisson summation, analytic continuation to `ℂ \ {1, 1/2}`, and special values at `s = 0, -1/2` |

## Main Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Key Lean Declarations |
| :--- | :--- |
| Eq. (2.1)–(2.2) | `modifiedKGLagrangian`, `modifiedKGOp`, `modifiedKGOp_harmonicTime_par`, `modifiedKGOp_harmonicTime_perp` |
| Eq. (2.3)–(2.6) | `roughMembraneDomain`, `membraneFlatten`, `bijOn_membraneFlatten`, `firstFundForm_membraneFlatten`, `det_firstFundForm_membraneFlatten` |
| Eq. (2.7)–(2.9) | `coordLaplaceBeltrami_membraneFlatten`, `coordLaplaceBeltrami_membraneFlatten_dimless`, `roughPerturbationPotential`, `spatialRoughNegOp`, `abs_inv_one_add_sq_sub_taylor` |
| Eq. (2.10)–(2.13) | `dirichletMode`, `dirichletMode_dirichletBC`, `spatialOpZeroPar_dirichletMode`, `spatialOpZeroPerp_dirichletMode`, `zeroOrderEigenParCorr`, `zeroOrderEigenPerpCorr`, `zeroOrderEigenParPaper`, `zeroOrderEigenPerpPaper` |
| Eq. (2.14)–(2.17) | `firstOrderShiftExact`, `firstOrderShiftAvg`, `firstOrderShiftExact_eq_avg_of_cos_orthog`, `totalEigenParPaper`, `totalEigenPerpPaper`, `totalEigenParCorr`, `totalEigenPerpCorr`, `totalEigenParExact`, `totalEigenPerpExact` |
| Eq. (3.1)–(3.7) | `spatialSpectralZeta`, `spatialSpectralZeta_eq_series`, `spatialSpectralZeta_eq_mellin`, `spatialSpectralZeta_poisson_integrand`, `zeroTempCasimirEnergy`, `zeroTempCasimirEnergy_eq` |
| Eq. (3.8)–(3.11) | `tendsto_zeroTempCasimirEnergy_div_length`, `casimirEnergyDensityParPaper`, `casimirEnergyDensityParCorr`, `casimirEnergyDensityPerpPaper`, `casimirEnergyDensityPerpCorr`, `hasDerivAt_casimirEnergyDensity*`, `casimirForceDensity*` |
| Eq. (3.12)–(3.14) & Fig. 1 | `periodicRoughness`, `integral_roughPerturbationPotential_periodic`, `tendsto_casimirEnergyDensity*_periodic`, `forceTaylor*`, `periodicForceApprox*`, `abs_*Factor_sub_taylor*`, `abs_casimirForceDensity*_periodic_sub_taylor*`, `abs_casimirForceDensityPar*_gt_perp*`, `casimirForce_fig1_witness` |
| Eq. (4.3)–(4.10) & Figs. 2–3 | `matsubaraFreq`, `matsubaraMode`, `finiteTempEigen`, `finiteTempSpectralZeta_eq_mellin`, `finiteTempHeatKernel_eq_add_poisson`, `finiteTempZeta`, `hasDerivAt_finiteTempZeta_zero`, `finiteTempCasimirEnergy_eq_neg_half_deriv`, `zeroTempCasimirEnergy_lt_finiteTempCasimirEnergy`, `finiteTempCasimirEnergy_strictMono_temp`, `finiteTempCasimir_fig23_witness` |

## Formalization Notes

This document records mathematical discrepancies observed when formalizing Byron Droguett and Claudio Bórquez, *"Casimir effect of a rough membrane in an Aether-like Lorentz-violating scenario"*, `arXiv:2404.13187v3` (`main.tex`). All physical positivity, non-degeneracy, and perturbative integrability hypotheses (such as `0 < 1 + σ₁`, `σ₂ < 1`, `0 < a`, `L ≠ 0`, `0 < ξ`, `|h(uL)/a| < 1`, and `∫ M < 1/a²`) are stated explicitly in Lean rather than listed here.

For each discrepancy below, [ErrataCounterexamples.lean](Papers/arxiv_2404_13187/ErrataCounterexamples.lean) supplies a compiling counterexample on the formalization's concrete operators and spectral functions satisfying all standing assumptions, alongside the sharp repaired result.

### 1. Exponent of `(1 - σ₂)` in Eq. (2.13) and Downstream Section 3 Expressions

- **Source location**: `main.tex` (`arXiv:2404.13187v3`), Section 2, Eq. (2.13) (`\label{autova0}`, lines 282–303), propagating into Eqs. (2.16)–(2.17) (`\label{totaleingenvalparal}`, lines 325–356), Eqs. (3.1)–(3.2) (`\label{ZetaP//}`, lines 364–391), Eqs. (3.4)–(3.5) (`\label{R12paral}`, lines 402–427), and Eqs. (3.8)–(3.14) (lines 467–539).
- **Discrepancy**: In Eqs. (2.11)–(2.12) (`\label{SpatialOperatorparal}`, lines 265–276) and Eq. (2.15) (lines 312–322), the spatial aether factor `(1 - σ₂)` appears linearly (`-(1 - σ₂) ∂_u² / L²`, `-(1 - σ₂) ∂_v² / a²`, and `M_⊥ = (1 - σ₂) M`), matching the second-derivative term in Eq. (2.2). However, Eq. (2.13) writes `(1 - σ₂)^2` in the zeroth-order eigenvalues `λ^{(0)}_{n,m,∥}` and `λ^{(0)}_{n,m,⊥}`, which then propagates into `r_{2,∥}`, `r_{1,⊥}`, `E_{C_{∥,⊥}}`, `F_{C_{∥,⊥}}`, and Eq. (3.14).
- **Counterexamples & repair**:
  - `erratum1_standing_assumptions_jointly_hold` verifies joint satisfiability of all geometric, flattening (`BijOn`), and spectral positivity conditions at `L = 10, a = 1, σ₁ = 1/50, σ₂ = 3/100, h = 0`.
  - `erratum1_par_eigenvalue_counterexample` and `erratum1_perp_eigenvalue_counterexample` show on `dirichletMode 1 1` at `(1/2, 1/2)` that `spatialOpZeroPar` and `spatialOpZeroPerp` equal `(1 + σ₁) * zeroOrderEigen*Corr` and strictly differ from `(1 + σ₁) * zeroOrderEigen*Paper`.
  - `erratum1_energy_and_force_counterexample` separates `casimirEnergyDensity*Paper` and `casimirForceDensity*Paper` from the operator-consistent quantities `casimirEnergyDensity*Corr` and `casimirForceDensity*Corr`, and verifies both the `L → ∞` `Tendsto` limits and `F_C = -∂_a E_C` `HasDerivAt` identities for the repaired expressions.

### 2. Missing `-cos(2 m π u)` Moment in First-Order Perturbation Eq. (2.14)

- **Source location**: `main.tex` (`arXiv:2404.13187v3`), Section 2, Eq. (2.14) (`\label{per1}`, lines 304–309).
- **Discrepancy**: Integrating the first-order perturbation `-(1 + σ₁)⁻¹ M(u) ∂_v²` against the unperturbed eigenfunction `φ^{(0)}_{n,m}(u, v) = 2 sin(n π v) sin(m π u)` over `(0, 1)²` uses `2 sin²(m π u) = 1 - cos(2 m π u)`, giving
  `-(n π)² / (1 + σ₁) ∫₀¹ (1 - cos(2 m π u)) M(u) du` (`firstOrderShiftExact_eq`).
  The text states before Eq. (2.14) that for periodic functions `ĥ`, only the `1` term contributes, omitting `-cos(2 m π u)`. For a periodic boundary `h(x) = ε cos(2π x / L + θ)` (`ε ≠ 0`), the `m = 1` and `m = 2` cosine moments of `M(u) = 2 ĥ / a³ - 3 ĥ² / a⁴` are nonzero whenever the corresponding phase coefficient does not vanish (e.g. `θ = 0` gives `∫₀¹ cos(2π u) M(u) du = ε / a³` and `∫₀¹ cos(4π u) M(u) du = -3 ε² / (4 a⁴)`). The formula in Eq. (2.14) holds identically for all `m ≥ 3`, and the omitted oscillatory `m = 1, 2` terms vanish in the `L → ∞` Casimir energy density limit.
- **Counterexample & repair**: `erratum2_cosine_modes_counterexample` (via `firstOrderShift_sinusoidal_modes` and `firstOrderShiftExact_eq_avg_of_cos_orthog`) verifies all flattening and perturbative truncation hypotheses on `h(x) = (1/20) cos(2π x / 10)` (`L = 10, a = 1, σ₁ = 1/50, θ = 0`), proves `firstOrderShiftExact ≠ firstOrderShiftAvg` at `m = 1` and `m = 2`, proves exact equality for all `m ≥ 3`, and recovers the `L → ∞` periodic Casimir energy density limit.

### 3. Omitted `-(1/2) σ₁ σ₂` Term in Eq. (3.13) and Tacit `σ₂ > 0` Sign Condition in Section 3

- **Source location**: `main.tex` (`arXiv:2404.13187v3`), Section 3, Eq. (3.13) (lines 515–526) and the comparison prose on p. 8 (line 540).
- **Discrepancies**:
  1. Expanding the parallel prefactor `(1 + σ₁)^(-1/2) (1 - σ₂)⁻¹` to second order around `(0, 0)` yields `1 - (1/2) σ₁ + σ₂ + (3/8) σ₁² - (1/2) σ₁ σ₂ + σ₂²` (`forceTaylorParExact2`). Equation (3.13) (`forceTaylorParPaper`) omits the `-(1/2) σ₁ σ₂` cross term. Subtracting Eq. (3.14) from Eq. (3.13) gives `σ₂ (3 - σ₁)` (`forceTaylorParPaper_sub_perpPaper`), whereas subtracting Eq. (3.14) from the exact second-order expansion gives `(3/2) σ₂ (2 - σ₁)` (`forceTaylorParExact2_sub_perpPaper`)—and when also correcting `(1 - σ₂)²` per Erratum #1, the difference is `(3/2) σ₂ - (3/4) σ₁ σ₂ + (3/8) σ₂²` (`forceTaylorParCorr2_sub_perpCorr2`).
  2. Line 540 states unconditionally that the magnitude of the parallel Casimir force density is always greater than that of the perpendicular force density. This relies tacitly on `σ₂ > 0`: for `σ₂ = 0` the magnitudes are equal, and for `σ₂ < 0` the ordering reverses (`|F_{C,∥}| < |F_{C,⊥}|`) in both the paper's and operator-consistent formulations (`abs_casimirForceDensityParPaper_lt_perpPaper_of_neg`, `abs_casimirForceDensityParCorr_lt_perpCorr_of_neg`).
- **Counterexample & repair**: `erratum3_taylor_and_sign_counterexample` demonstrates the `3/10000` mismatch and shifted difference at `σ₁ = 1/50, σ₂ = 3/100`, the cubic remainder bound `abs_parPaperFactor_sub_taylorExact2`, and the strict magnitude reversal at `σ₂ = -3/100` alongside equality at `σ₂ = 0` and the `σ₂ > 0` inequality at `σ₂ = 3/100`.

### 4. Missing `(1 + σ₁)^(-s)` Factor in the Zero-Mode Term of Eq. (4.8)

- **Source location**: `main.tex` (`arXiv:2404.13187v3`), Section 4, Eq. (4.8) (lines 654–661).
- **Discrepancy**: Applying Poisson resummation over the Matsubara index `k ∈ ℤ` in Eq. (4.7) extracts `(1 + σ₁)^(-1/2)` in front of the quadrant Epstein zeta continuation at `s - 1/2`. Because `spatialSpectralZeta σ₁ r₁ r₂ (s - 1/2)` already contains `(1 + σ₁)^(s - 1/2)`, rewriting the `k = 0` term via `spatialSpectralZeta σ₁ r₁ r₂ (s - 1/2)` requires multiplying by `(1 + σ₁)^(-s)` (`finiteTempZetaZeroPart`). Equation (4.8) omits this factor (`finiteTempZetaZeroPartPaper`), so the two expressions differ whenever `σ₁ ≠ 0` and `Re(s) > 1/2` (e.g. `s = 2`). At `s = 0`, `(1 + σ₁)^0 = 1` and the pole cancellation `s / Γ(s + 1) = 0` make the derivatives at `s = 0` identical (`hasDerivAt_finiteTempZetaZeroPart_zero`, `hasDerivAt_finiteTempZetaZeroPartPaper_zero`), leaving Eq. (4.9) (`ζ'_O(0)`) and Eq. (4.10) (`E_C`) valid.
- **Counterexample & repair**: `erratum4_finite_temp_zero_mode_counterexample` separates `finiteTempZetaZeroPart` and `finiteTempZetaZeroPartPaper` at `s = 2` (`σ₁ = 1/50, σ₂ = 3/100, a = 1, L = 10, ξ = 1`) while verifying identical `s = 0` derivatives and Eq. (4.10) Casimir energy recovery.
