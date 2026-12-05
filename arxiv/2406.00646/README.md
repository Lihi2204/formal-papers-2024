# A Detailed Analysis of the Origin of Deep-Decoupling Oscillations

Lean 4 formalization of John Bailie, Henk A. Dijkstra, and Bernd Krauskopf, *"A detailed analysis of the origin of deep-decoupling oscillations"* (`arXiv:2406.00646v1`, compiled TeX source `BDK_AMOC_ARVIX.tex`).

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled LaTeX source `BDK_AMOC_ARVIX.tex` (`arXiv:2406.00646v1`, Bailie, Dijkstra, and Krauskopf) during formal verification, together with the exact corrected statements formalized in `Papers/arxiv-2406.00646/`.

### 1. Missing Square in the Curvature-Extremum Equation (Section 4, Eq. (6), lines 192–202)

- **Compiled statement**: Eq. (6) writes the condition `dκ/dρ = 0` for the maximum-curvature points `ρ±` of `K_ε(ρ)` as `G(ρ) = 0`, where the constant term in `G(ρ)` is printed as `8ε² - 4(κ₁ - κ₂)` without squaring `κ₁ - κ₂`.
- **Note**: Differentiating the signed curvature `κ(ρ) = K_ε''(ρ) / (1 + (K_ε'(ρ))²)^(3/2)` of `K_ε(ρ) = (κ₁ + κ₂)/2 + ((κ₂ - κ₁)/2) tanh((ρ - η)/ε)` yields a numerator proportional to `(κ₁ - κ₂)` times
  $$G_{\mathrm{exact}}(\rho) = 8\varepsilon^2 - 4(\kappa_1 - \kappa_2)^2 + \bigl(9\varepsilon^2 + 8(\kappa_1 - \kappa_2)^2\bigr)\cosh\!\left(\frac{2(\rho - \eta)}{\varepsilon}\right) - \varepsilon^2 \cosh\!\left(\frac{6(\rho - \eta)}{\varepsilon}\right),$$
  so the printed polynomial `G_{\mathrm{printed}}(\rho)` differs identically from `G_{\mathrm{exact}}(\rho)` by
  $$G_{\mathrm{printed}}(\rho) - G_{\mathrm{exact}}(\rho) = 4(\kappa_2 - \kappa_1)(1 + \kappa_2 - \kappa_1).$$
  At the paper's canonical parameters `(κ₁, κ₂, ε, η) = (0.1, 1.0, 0.009, -0.17)`, the true inflection points `ρ⁻` and `ρ⁺` satisfy `G_{\mathrm{exact}}(ρ±) = 0` and `(dκ/dρ)(ρ±) = 0`, whereas `G_{\mathrm{printed}}(ρ±) = 6.84 ≠ 0`.
- **Formalization**: Both `curvatureRootFun` (`G_{\mathrm{exact}}`) and `printedCurvatureRootFun` (`G_{\mathrm{printed}}`) are defined in `Papers/arxiv-2406.00646/CurvatureZones.lean` (`curvatureRootFun_sub_printed`, `curvatureRootFun_eq_zero_iff`), and the counterexample is proved in `Papers/arxiv-2406.00646/ErrataWitnesses.lean` (`erratum1_printed_curvatureRootFun_counterexample`).

### 2. Sign discrepancy `η = 0.05` Instead of `η = -0.05` (Section 5.2, Fig. 6(b) caption line 273 and line 284)

- **Compiled statement**: The caption of Fig. 6(b) (line 273) and Section 5.2 (line 284) state that for `(κ₁, κ₂, ε) = (0.1, 1.0, 0.009)` and `η = 0.05`, the system undergoes two Hopf bifurcations `H` as `μ` varies and possesses a branch of periodic orbits `Γ` in `S` between them.
- **Note**: Every Hopf bifurcation equilibrium of the non-dimensional Welander system satisfies `tr(Df) = -(1 + 2 K_ε(ρ) + K_ε'(ρ) ρ) = 0`; since `K_ε(ρ) > 0` and `K_ε'(ρ) > 0`, this requires `ρ < 0` (`density_neg_of_hopfBifurcationPoint` in `PeriodicOrbits.lean`). When `η = 0.05 > 0`, for `ρ ≥ 0` one has `tr(Df) ≤ -1.2 < 0`, while for `ρ < 0` the rapid decay of `sech²((ρ - 0.05)/0.009)` forces `|K_ε'(ρ) ρ| ≤ 0.01`, so `tr(Df) ≤ -1.19 < 0` on all of `ℝ²`. By Bendixson's criterion, for `(κ₁, κ₂, ε, η) = (0.1, 1.0, 0.009, 0.05)` and every `μ ∈ ℝ`, there are zero Hopf bifurcations, zero Bogdanov–Takens points, and zero non-constant periodic orbits. The intended slice (matching Fig. 7(a) at `(μ, η) = (0.32, -0.05)`) is `η = -0.05`, where `tr(Df) = +2.3 > 0` at `ρ = -0.05` and two distinct Hopf bifurcations `μ₁ < μ₂` exist.
- **Formalization**: Proved in `Papers/arxiv-2406.00646/ErrataWitnesses.lean` (`erratum2_eta_pos_no_hopf_or_periodicOrbit` and `hopf_at_intended_eta_neg`).

### 3. Slope of `K_ε(ρ)` at the Threshold `ρ - ρ₀ = g*` (Section 2, line 110)

- **Compiled statement**: The prose remark after Eq. (2) states that at the threshold `ρ - ρ₀ = g*`, the slope of the dimensional convective exchange function `K_ε(ρ) = (k₁ + k₂)/2 + ((k₂ - k₁)/2) tanh((ρ - ρ₀ - g*)/ε)` is `1 / ε`.
- **Note**: Differentiating `K_ε(ρ)` with respect to `ρ` gives
  $$K_\varepsilon'(\rho) = \frac{k_2 - k_1}{2\varepsilon}\operatorname{sech}^2\!\left(\frac{\rho - \rho_0 - g^*}{\varepsilon}\right),$$
  which evaluates at `ρ - ρ₀ = g*` to `(k₂ - k₁) / (2ε)`, equaling `1 / ε` only when `k₂ - k₁ = 2` (for the canonical parameters `k₁ = 0.1`, `k₂ = 1.0`, `ε = 0.009`, `(k₂ - k₁) / (2ε) = 50 ≠ 1000 / 9 = 1 / ε`).
- **Formalization**: Proved in `Papers/arxiv-2406.00646/Model.lean` (`deriv_dimExchange_at_threshold`) and instantiated in `Papers/arxiv-2406.00646/ErrataWitnesses.lean` (`erratum3_dimExchange_slope_counterexample`).

## Source & Attribution

- **Title**: *A detailed analysis of the origin of deep-decoupling oscillations*
- **Author(s)**: John Bailie, Henk A. Dijkstra, Bernd Krauskopf
- **Copyright**: Copyright © 2024 John Bailie, Henk A. Dijkstra, Bernd Krauskopf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.00646 (`arXiv:2406.00646v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every analytical definition, dynamical systems reduction, geometric decomposition, bifurcation characterization, nonautonomous adiabatic tracking estimate, boundary-value formulation, and global parameter-regime bound in `arXiv:2406.00646v1` is formalized inside `namespace Papers.arxiv_2406_00646` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical continuation plots produced by AUTO (`Fig. 1`, `Fig. 2(a)–(b)`, `Fig. 3`, `Fig. 4`, `Fig. 5`, `Fig. 6`, `Fig. 7`, `Fig. 8`, `Fig. 9`) are outside the scope of symbolic proof, while all underlying algebraic/differential-equation characterizations and parameter-regime boundaries are proved rigorously.

## Module Map

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv-2406.00646.lean` | Overview | Root umbrella importing and re-exporting all 9 modules below. |
| `Papers/arxiv-2406.00646/Model.lean` | Sec. 2 (Eqs. (1)–(3)) | Dimensional and non-dimensional Welander box models (`dimWelanderField`, `welanderField`), exact non-dimensionalization equivalence (`dimWelanderSolEquiv`), global forward existence/uniqueness (`existsUnique_globalForwardODESol_welanderField`), and positively invariant absorbing box (`absorbingBox_positivelyInvariant`, `periodic_mem_absorbingBox`). |
| `Papers/arxiv-2406.00646/PiecewiseLimit.lean` | Sec. 3 (Eq. (4)) | Piecewise-smooth limit `ε = 0`, linear zone flows (`linearFlow`), Filippov differential inclusion (`filippovWelanderSet`, `IsFilippovWelanderSol`), non-existence of periodic orbits confined to `R₁` or `R₂`, and necessity of two switching-line crossings (`exists_two_switchingLine_crossings`). |
| `Papers/arxiv-2406.00646/PiecewisePeriodic.lean` | Sec. 3 (Fig. 2) | Boundary equilibrium curves `BE₁` and `BE₂` (`isBoundaryEquilibrium1`, `isBoundaryEquilibrium2`) and constructive Poincaré-return proof of a piecewise-smooth periodic orbit at `(κ₁, κ₂, μ, η) = (0.1, 1.0, 0.219, -0.17)` (`exists_piecewise_welander_periodicOrbit`). |
| `Papers/arxiv-2406.00646/CurvatureZones.lean` | Sec. 4 (Eqs. (5)–(9)) | Signed curvature `graphCurvature` of `K_ε(ρ)`, exact inflection root function `curvatureRootFun` (correcting Eq. (6)), strict global curvature extrema `lowerCurvatureRho`/`upperCurvatureRho`, `ε → 0` convergence (`tendsto_lowerCurvatureRho_zero`, `tendsto_upperCurvatureRho_zero`), and five-way phase-space partition into `R₁`, `Σ⁻`, `S`, `Σ⁺`, and `R₂`. |
| `Papers/arxiv-2406.00646/PeriodicOrbits.lean` | Sec. 5 (Fig. 6) | Equilibrium parametrization `equilibriumMuOfDensity`, Jacobian determinant and trace (`welanderDet`, `welanderTrace`), Hopf/saddle-node/Bogdanov–Takens predicates, existence of two Hopf bifurcations on `η = -0.17` (`hopf_at_canonical_eta_neg`), and mutually exclusive four-regime classification (`periodicOrbit_four_regime_classification`: `P_S`, `P₁`, `P₂`, `W`). |
| `Papers/arxiv-2406.00646/DriftingFlux.lean` | Sec. 6 (Eq. (10), Fig. 8) | Nonautonomous linear ramp `driftingMu`, global forward well-posedness and box invariance (`driftingSol_mem_absorbingBox`), Grönwall adiabatic tracking bound relative to frozen-`μ` orbits (`dist_driftingSol_frozenSol_exp_le`), and monotonic crossing order `P₂ → W → P₁` (`drifting_regime_transition_order`, `canonicalRamp_witness`). |
| `Papers/arxiv-2406.00646/TangenciesAndBVP.lean` | Sec. 5.1 & App. A (Eqs. (11)–(12)) | Geometric tangencies `IsTangentToLowerBoundary` (`T⁻`) and `IsTangentToUpperBoundary` (`T⁺`), and equivalence between the rescaled `[0, 1]` periodic BVP with curvature-root phase condition (`SolvesRescaledPeriodicBVP`) and periodic orbits (`rescaledBVP_iff_periodicOrbit`, `bvp_phase_fold_iff_tangency`). |
| `Papers/arxiv-2406.00646/ErrataWitnesses.lean` | Sec. 2, Eq. (6), Sec. 5.2 | Formal counterexamples and positive repairs for the three formalization notes in `arXiv:2406.00646v1` (`erratum1_printed_curvatureRootFun_counterexample`, `erratum2_eta_pos_no_hopf_or_periodicOrbit`, `hopf_at_intended_eta_neg`, `erratum3_dimExchange_slope_counterexample`). |
| `Papers/arxiv-2406.00646/RegimeWitnesses.lean` | Secs. 5.3 & 7 (Figs. 6 & 9) | Existence of Bogdanov–Takens (`BT`) and saddle-node (`S`) bifurcations (`exists_bogdanovTakens_and_saddleNode_canonical`), disappearance of Hopf and BT bifurcations for `ε ≥ 0.148` (`no_hopfBifurcation_of_eps_ge`, `no_bogdanovTakens_of_eps_ge`), global disappearance of periodic orbits for `ε ≥ 1 / 2` (`no_periodicOrbit_of_eps_ge`), and regime confinement (`isRegimePS_of_periodicOrbit_large_eps`). |
