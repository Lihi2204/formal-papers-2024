# SWIFT: A Monotonic, Flux-Form Semi-Lagrangian Tracer Transport Scheme for Flow with Large Courant Numbers

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four formula discrepancies observed in the compiled LaTeX source
(`main.tex`) of Thomas M. Bendall and James Kent, *"SWIFT: A
Monotonic, Flux-Form Semi-Lagrangian Tracer Transport Scheme for Flow with Large Courant Numbers"*
(`arXiv:2405.20006v3`, 2024-05-30). Each entry cites the exact equation and line range in
`arXiv:2405.20006v3`, states the amended formulation used in the formalization, and points to
compiling Lean 4 counterexamples constructed on strictly positive meshes, positive densities, and
positive time steps.

---

### 1. Negative-velocity integer and fractional flux formulas (Section 2.1.3)

- **Source location (`arXiv:2405.20006v3`)**:
  - `main.tex`, lines 293–299, Eq. (13) (and the constant-density specialization Eq. (16), lines
    321–327),
  - `main.tex`, lines 302–308, Eq. (14).
- **Note**:
  1. In Eq. (13) (and Eq. (16)), the $u_{i+1/2} < 0$ branch of the integer mass flux
     $F^{int}_{i+1/2}$ is written as
     $+\frac{1}{S_{i+1/2}\Delta t}\sum_{j=1}^{|c^{int}_{i+1/2}|} \rho_{i+j} V_{i+j}$, omitting the
     leading minus sign required so that negative velocity transports mass in the negative
     direction and satisfies $F^{int}_{i+1/2} = K(u_{i+1/2} - \widehat{u}^{frac}_{i+1/2})$ (Eq.
     (17)) on a constant field $\rho \equiv K$.
  2. In Eq. (14), the $u_{i+1/2} < 0$ branch of the fractional mass flux $F^{frac}_{i+1/2}$ is
     written with departure-cell volume $V_{i+1+c^{int}_{i+1/2}}$. Since
     $c^{int}_{i+1/2} \le 0$ when $u_{i+1/2} < 0$ (consistent with the paper's signed
     $c^{frac}_{i+1/2}$ definition in Eq. (11), `main.tex` lines 274–281), the departure cell
     lies to the right at index $i + 1 + |c^{int}_{i+1/2}| = i + 1 - c^{int}_{i+1/2}$, not
     $i + 1 + c^{int}_{i+1/2}$.
- **Counterexamples**:
  - `Papers.arxiv_2405_20006.erratum1_printedEq13_counterexample`
    (`Papers/arxiv_2405_20006/OneDimFFSL.lean`): on a uniform positive mesh ($V \equiv 1$,
    $S \equiv 1$, $\Delta t = 1$), constant field $q \equiv 1$, and velocity $u \equiv -1$,
    `printedEq13IntFlux + ffslFracFlux` evaluates to $+1 \ne -1 = 1 \cdot u_0$.
  - `Papers.arxiv_2405_20006.erratum1_printedEq14_counterexample`
    (`Papers/arxiv_2405_20006/OneDimFFSL.lean`): on a positive non-uniform mesh ($V_2 = 4$,
    $V_k = 1$ for $k \ne 2$, $S \equiv 1$, $\Delta t = 1$), constant field $q \equiv 1$, and
    velocity $u \equiv -3/2$ ($c^{int}_0 = -1$), `printedEq14FracFlux` reads cell $0$ ($V_0 = 1$)
    instead of departure cell $2$ ($V_2 = 4$), yielding $-1/8 \ne -1/2 = \widehat{u}^{frac}_0$.
- **Formalized statement**: `ffslIntFlux`, `ffslFracFlux`, `ffslFlux1D`, and constant-flux identity
  `ffslFlux1D_const` (`Papers/arxiv_2405_20006/OneDimFFSLCore.lean`), using the leading minus sign
  in the $u < 0$ branch of $F^{int}$ and departure-cell index $i + 1 - c^{int}$ in $F^{frac}$.

---

### 2. Time-level superscripts in the 1D mixing-ratio update (Section 2.2)

- **Source location (`arXiv:2405.20006v3`)**: `main.tex`, lines 413–415, Eq. (27).
- **Note**: Eq. (27) prints $m^{n+1} = (\rho m)^n / \rho^n$, using time-level-$n$ quantities
  rather than the updated time-level-$(n+1)$ tracer mass and density
  $m^{n+1} = (\rho m)^{n+1} / \rho^{n+1}$.
- **Counterexample**: `Papers.arxiv_2405_20006.erratum2_printedEq27_counterexample`
  (`Papers/arxiv_2405_20006/OneDimFFSL.lean`): on $\rho \equiv 1$, $V \equiv 1$, $S \equiv 1$,
  $\Delta t = 1$, $F \equiv 1$, and step tracer $m_k = 1$ ($k < 0$), $m_k = 0$ ($k \ge 0$),
  `printedEq27TracerMix` returns $0$, so $\rho^{n+1}_0 m^{n+1}_0 = 0 \ne 1 = (\rho m)^{n+1}_0$.
- **Formalized statement**: `tracerMixStep1D`, `tracerMixStep1D_const`, and
  `tracerMixStep1D_mem_Icc` (`Papers/arxiv_2405_20006/OneDimFFSL.lean`).

---

### 3. Omitted time step $\Delta t$ in 2D advective tracer SWIFT denominator (Section 3.3)

- **Source location (`arXiv:2405.20006v3`)**: `main.tex`, lines 598–600, Eq. (50).
- **Note**: Eq. (50) writes
  $\sigma^{n+1} = \sigma - \Delta t \nabla_x \cdot \mathcal{F}^x(\sigma, u^x, V) - \nabla_y \cdot \mathcal{F}^y(\sigma, u^y, V)$,
  omitting the factor $\Delta t$ before $\nabla_y \cdot \mathcal{F}^y(\sigma, u^y, V)$. When
  $\Delta t \ne 1$ and $\nabla_y \cdot u^y \ne 0$, this breaks constant-tracer preservation and
  equivalence with conservative tracer SWIFT at $\rho \equiv 1$.
- **Counterexample**: `Papers.arxiv_2405_20006.erratum3_printedEq50_counterexample`
  (`Papers/arxiv_2405_20006/TwoDimSWIFTCore.lean`): on a doubly-periodic uniform positive mesh
  ($V \equiv 1$, $S_x \equiv 1$, $S_y \equiv 1$, $\Delta t = 2$), $u^x \equiv 0$, alternating
  $u^y_{i,j} = \pm 1/8$, and unit tracer $m \equiv 1$ (with $\sigma^x \equiv 1 > 0$,
  $\sigma^y \ge 1/2 > 0$, and $\sigma^{n+1}_{0,0} = 1/2 > 0$), dividing $(\sigma m)^{n+1}_{0,0}$ by
  `printedEq50SigmaNext2D` returns $2/3 \ne 1$, whereas the repaired denominator returns $1$.
- **Formalized statement**: `swiftSigmaNext2D`, `swiftAdvTracerStep2D`, and unit-density
  equivalence `swiftAdvTracerStep2D_eq_swiftTracerMixStep2D_one`
  (`Papers/arxiv_2405_20006/TwoDimSWIFTCore.lean`), together with 2D monotonicity
  `swiftAdvTracerStep2D_ppmLimited_mem_Icc` (`Papers/arxiv_2405_20006/TwoDimSWIFT.lean`).

---

### 4. Three-dimensional SWIFT density flux-divergence summary and intermediate densities (Section 5.1.1)

- **Source location (`arXiv:2405.20006v3`)**:
  - `main.tex`, lines 956–958, Eq. (64),
  - `main.tex`, lines 960–967, Eqs. (65b)–(65d),
  - `main.tex`, lines 969–972, Eq. (66).
- **Note**:
  1. In Eq. (64), the flux-divergence summary writes
     $\rho^{n+1} = \rho^n - \Delta t \nabla_x \cdot F^x - \Delta t \nabla_y \cdot F^y - \frac{\Delta t}{2}\nabla_z \cdot F_1^z - \frac{\Delta t}{2}\nabla_z \cdot F_2^z$,
     applying an extra factor of $1/2$ to the vertical divergences even though the 5-stage update
     Eqs. (61a)–(61e) already halves the vertical wind to $u^z / 2$ inside $F_1^z$ and $F_2^z$ and
     multiplies each vertical divergence by $\Delta t$.
  2. In Eqs. (65b)–(65d), the flux formulas write
     $F_2^z = \mathcal{F}^z(\rho_A^{xy}, u^z/2, V)$,
     $F^x = [\mathcal{F}^x(\rho_A^z, u^x, V) + \mathcal{F}^x(\rho_A^y, u^x, \sigma^y V)] / 2$,
     and $F^y = [\mathcal{F}^y(\rho_A^z, u^y, V) + \mathcal{F}^y(\rho_A^x, u^y, \sigma^x V)] / 2$,
     omitting the deformed volume factors $\sigma^{xy}$ in $F_2^z$ and $\sigma^z$ in the first
     summands of $F^x$ and $F^y$ that appear in the 5-stage scheme Eqs. (61b)–(61e).
  3. In Eq. (66), the intermediate densities for consistent tracer transport are written as
     $\rho^x = \rho^n - \Delta t \nabla_x \cdot F^x$ and
     $\rho^y = \rho^n - \Delta t \nabla_y \cdot F^y$, subtracting from $\rho^n$ rather than the
     post-vertical density $\rho^z = \rho^n - \Delta t \nabla_z \cdot F_1^z$. Because the tracer
     stages Eqs. (67b)–(67c) update $(\rho m)^x, (\rho m)^y$ from $(\rho m)^z$, dividing by
     $\rho^n - \Delta t \nabla_{x,y} \cdot F^{x,y}$ breaks constant-tracer consistency whenever
     $\nabla_z \cdot F_1^z \ne 0$.
- **Counterexamples** (`Papers/arxiv_2405_20006/ThreeDimSWIFT.lean`):
  - `Papers.arxiv_2405_20006.erratum4_printedEq64_counterexample`: on $\rho \equiv 1$, unit
    mesh, $u^x = u^y \equiv 0$, $\Delta t = 1$, and localized vertical wind $u^z = 1/2$ on
    $k = 0$, `printedEq64Density3D` yields $3/4 \ne 1/2 = 1 - \Delta t \nabla \cdot \mathbf{u}$,
    differing from both `swift3DDensityStep` and 3D divergence-linearity.
  - `Papers.arxiv_2405_20006.erratum4_printedEq65c_counterexample`: on horizontally varying
    positive density $\rho_{i,j,k} = 2$ for $i = 1$ ($1$ elsewhere), unit mesh, $u^x \equiv 1$,
    $u^y \equiv 0$, $u^z = 1$ at $k = 0, i \in \{-1, 0, 1\}$, `printedEq65cFluxX3D` disagrees with
    `swift3DFluxX` at $(1, 0, 0)$ ($7/4 \ne 3/2$) and its horizontal flux divergence disagrees
    with `swift3DRhoXY`.
  - `Papers.arxiv_2405_20006.erratum4_printedEq66_counterexample`: on $\rho \equiv 1$, unit
    mesh, $u^x = u^y \equiv 0$, and $u^z = 1/2$ at $k = 0$, `printedEq66RhoX3D` evaluates to $1$
    instead of `swift3DRhoX` $= \rho^z = 3/4$ at $(0, 0, 0)$, which breaks tracer consistency on
    $m \equiv 1$ ($3/4 \ne 1$).
- **Formalized statement**: `swift3DFluxZ2`, `swift3DFluxX`, `swift3DFluxY`, `swift3DRhoX`,
  `swift3DRhoY`, `swift3DDensityStep_eq_flux_div`, and `swift3DDensityStep_divergence_linear`
  (`Papers/arxiv_2405_20006/ThreeDimSWIFT.lean`), together with 3D tracer consistency and
  arbitrary-Courant monotonicity in `Papers/arxiv_2405_20006/ThreeDimSWIFTTracer.lean`.

## Source & Attribution

- **Title**: *SWIFT: A Monotonic, Flux-Form Semi-Lagrangian Tracer Transport Scheme for Flow with Large Courant Numbers*
- **Authors**: Thomas M. Bendall, James Kent
- **Copyright**: Copyright © 2024 Crown Copyright, Met Office, and the authors (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2405.20006](https://arxiv.org/abs/2405.20006) (`arXiv:2405.20006v3`, 2024-05-30, `arXiv math.NA`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is licensed without warranties; see Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2405_20006.lean`, `Papers/arxiv_2405_20006/*.lean`, and `README.md`) is an AI-generated adaptation of `arXiv:2405.20006v3` in which the paper's mathematical definitions, analytical benchmark fields, and proofs are formalized in Lean 4, with four compiled-source equation discrepancies repaired and documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This formalization verifies the mathematical theory of the SWIFT (Splitting With Improved FFSL for Tracers) flux-form semi-Lagrangian transport scheme from `arXiv:2405.20006v3` inside `namespace Papers.arxiv_2405_20006`.

- **Axioms**: Every theorem and counterexample is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axiomatized results.
- **What is formalized**:
  - Continuous conservative and advective tracer transport PDEs, exact space-time Leibniz equivalence, continuous divergence-linearity, and constant-mixing-ratio consistency (Section 1.1).
  - Discrete 1D divergence, Colella–Woodward Piecewise Parabolic Method (PPM) subgrid reconstruction with its strict monotonicity limiter, 1D FFSL Courant-number splitting and mass-flux operators, 1D density/advective/consistent-tracer schemes, conservation, divergence-linearity, consistency, and arbitrary-Courant 1D monotonicity and positivity via cumulative mass coordinate integration (Sections 1.2, 2.1–2.2, Appendix A).
  - 2D quadrilateral mesh operators, 2D COSMIC splitting, 2D SWIFT density, consistent conservative tracer, and advective tracer schemes, exact unit-density equivalence between advective and conservative SWIFT, conservation, horizontal symmetry, divergence-linearity, consistency, arbitrary-Courant 2D monotonicity and positivity, linear stability reduction of SWIFT to COSMIC, and an explicit Courant-number-2 doubly-periodic witness demonstrating COSMIC non-monotonicity alongside SWIFT monotonicity (Sections 2.3, 3, 4.1).
  - 3D mesh operators, 5-stage Strang-split 3D SWIFT density and consistent tracer schemes, conservative flux-divergence equivalence, conservation, 3D divergence-linearity, tracer consistency, arbitrary-Courant 3D monotonicity and positivity, and a Courant-number-2 3D non-vacuity witness (Section 5.1).
  - Vertically-shifted Charney–Phillips staggered mesh, volume/mass/density/vertical-flux remapping, identity tracer remapping, exact commutation of mass remapping with primary transport, and full 3D Charney–Phillips conservation, consistency, arbitrary-Courant monotonicity and positivity, together with a Courant-number-2 non-vacuity witness (Section 5.2).
  - All 2D and 3D analytical benchmark initial conditions (2D sinusoidal density, 2D sinusoidal tracer, Zalesak slotted cylinders, 3D linearly stratified density, and 3D step tracer) and velocity fields (2D constant background wind, Skamarock–Kent non-divergent deformational wind, 2D divergent deformational wind, and 3D Skamarock deformational wind) together with their periodicity, extrema, exact travelling-wave solutions, rigid-lid vertical boundary conditions, and analytical divergence identities (Sections 4, 5.3, Appendix B).
  - Compiling Lean counterexamples and amended formulations for four formula discrepancies in `arXiv:2405.20006v3` (see `## Formalization Notes`).
- **Scope boundary**: Numerical simulation runs in LFRic, empirical error-norm tables, and plotted profiles (Sections 4.1–4.4 and 5.3) are empirical experiments and are not re-executed.

---

## Section-to-Module Map

| Paper section (`arXiv:2405.20006v3`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sec. 1.1; Sec. 4; Sec. 5.3; App. B.1–B.2 | [`TransportTestCases.lean`](Papers/arxiv_2405_20006/TransportTestCases.lean) | `conservativeTransportOp`, `advectiveTransportOp`, `isConservativeTransportSol_mul`, `isAdvectiveTransportSol_of_conservative_mul`, `swiftTest2DDensity`, `swiftTest2DSineTracer`, `swiftTest2DSlottedCylinders`, `swiftTest2DConstWind`, `swiftTest2DNonDivDeformWind`, `swiftTest2DDivDeformWind`, `swiftTest3DDensity`, `swiftTest3DStepTracer`, `swiftTest3DSkamarockWind` |
| Sec. 1.2, 2.1.1–2.1.3; App. A | [`OneDimFFSLCore.lean`](Papers/arxiv_2405_20006/OneDimFFSLCore.lean) | `div1D`, `QuadPoly`, `ppmUnlimitedSubgrid`, `ppmLimitedSubgrid`, `isRangeBoundedSubgrid_ppmLimited`, `ppmLimitedFacetRecon`, `intCourant`, `fracWind`, `fracCourant`, `ffslFlux1D`, `ffslFlux1D_const` |
| Sec. 2.1.3–2.2 | [`OneDimFFSL.lean`](Papers/arxiv_2405_20006/OneDimFFSL.lean) | `densityStep1D`, `advectiveStep1D`, `tracerMassStep1D`, `tracerMixStep1D`, `densityStep1D_conservation_periodic`, `densityStep1D_divergence_linear`, `tracerMixStep1D_const`, `tracerMixStep1D_mem_Icc`, `tracerMixStep1D_ppmLimited_nonneg`, `erratum1_printedEq13_counterexample`, `erratum1_printedEq14_counterexample`, `erratum2_printedEq27_counterexample` |
| Sec. 2.3, 3.1–3.3 | [`TwoDimSWIFTCore.lean`](Papers/arxiv_2405_20006/TwoDimSWIFTCore.lean) | `div2D`, `cosmicDensityStep2D`, `cosmicTracerMixStep2D`, `swiftDensityStep2D`, `swiftDensityStep2D_eq_div_dryFlux`, `swiftTracerMassStep2D`, `swiftTracerMixStep2D`, `swiftAdvTracerStep2D`, `swiftAdvTracerStep2D_eq_swiftTracerMixStep2D_one`, `erratum3_printedEq50_counterexample` |
| Sec. 3.4, 4.1 | [`TwoDimSWIFT.lean`](Papers/arxiv_2405_20006/TwoDimSWIFT.lean) | `swiftDensityStep2D_conservation_periodic`, `swiftTracerMassStep2D_conservation_periodic`, `swiftDensityStep2D_swap2D`, `swiftDensityStep2D_divergence_linear`, `swiftTracerMixStep2D_const`, `swiftTracerMixStep2D_mem_Icc`, `swiftTracerMixStep2D_ppmLimited_nonneg`, `swiftAdvTracerStep2D_ppmLimited_mem_Icc`, `cosmicDensityStep2D_eq_swiftDensityStep2D_of_div_zero`, `cosmic_nonmonotone_vs_swift_monotone_ppmLimited` |
| Sec. 5.1.1 | [`ThreeDimSWIFT.lean`](Papers/arxiv_2405_20006/ThreeDimSWIFT.lean) | `div3D`, `swift3DDensityStep`, `swift3DDensityStep_eq_flux_div`, `swift3DDensityStep_conservation_horizPeriodic`, `swift3DDensityStep_conservation_triplyPeriodic`, `swift3DDensityStep_divergence_linear`, `erratum4_printedEq64_counterexample`, `erratum4_printedEq65c_counterexample`, `erratum4_printedEq66_counterexample` |
| Sec. 5.1.2 | [`ThreeDimSWIFTTracer.lean`](Papers/arxiv_2405_20006/ThreeDimSWIFTTracer.lean) | `swift3DTracerMassStep`, `swift3DTracerMixStep`, `swift3DTracerMassStep_conservation_horizPeriodic`, `swift3DTracerMassStep_conservation_triplyPeriodic`, `swift3DTracerMixStep_const`, `swift3DTracerMixStep_mem_Icc`, `swift3DTracerMixStep_ppmLimited_nonneg`, `swift3D_largeCourant_c2_nonvacuity` |
| Sec. 5.2 | [`CharneyPhillips.lean`](Papers/arxiv_2405_20006/CharneyPhillips.lean) | `cpShiftedVol`, `cpRemapMass`, `cpRemapDensity`, `cpRemapVertFlux`, `cpRemapDensity_commutes_transport`, `cpSwift3DTracerMixStep`, `cpSwift3DTracerMassStep_conservation`, `cpSwift3DTracerMixStep_const`, `cpSwift3DTracerMixStep_mem_Icc`, `cpSwift3DTracerMixStep_ppmLimited_nonneg`, `cpSwift3D_largeCourant_c2_nonvacuity` |
| Umbrella export | [`../arxiv-2405.20006.lean`](Papers/arxiv_2405_20006/) | Re-exports all eight modules above |

---

## Verification

Build the full paper package with:

```bash
lake build
```
