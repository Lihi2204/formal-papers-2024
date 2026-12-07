# Can solvents tie knots? Helical folds of biopolymers in liquid environments (`arXiv:2412.20181v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Can solvents tie knots? Helical folds of biopolymers in liquid environments*
- **Author(s)**: Rhoslyn Coles, Myfanwy E. Evans
- **Copyright**: Copyright © 2025 Rhoslyn Coles, Myfanwy E. Evans (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.20181 (`arXiv:2412.20181v2`); arXiv cond-mat.soft (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the analytical definitions, integral-geometric identities, and
thermodynamic coefficient properties of `arXiv:2412.20181v2` (`main.tex` and
`suppliementary_material.tex`) in Lean 4 on canonical integral-geometric and convex-body carriers
in `EuclideanSpace ℝ (Fin 3)` (`PaperLib.Geometry.Integral.HadwigerEuler3D` and
`PaperLib.Geometry.Integral.MorphometricValuations3D`). All declarations live in
`namespace Papers.arxiv_2412_20181` and are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

### Scope Notes

- Every analytical definition and theorem in `main.tex` and `suppliementary_material.tex` is
  formalized, including the morphometric solvation free energy `\mathbf{F}_{\mathrm{sol}}`
  (equation `eq:free_energy_solvation`, `main.tex:74-76`), the hard-sphere thermodynamic coefficients
  `(p, \sigma, \kappa, \bar{\kappa})` (`main.tex:321-326`), the simple-tube property
  (condition `cond:simple_tube_property`, `main.tex:278-281`), Proposition
  `prop:embeddedMeasuresOfThreadedBead` (`suppliementary_material.tex:58-68`), shape independence
  of simple-tube morphometric measures, constancy of solute volume for physical arrangements, the
  baseline solvation free energy `\mathbf{F}_{\mathrm{sol}}^0` for fully solvated curves, the
  scale-invariant length ratio `\ell = (n - 1) e / r_t`, and the sign properties of the
  hard-sphere coefficients across `\eta \in (0, 1)` and the physiological regime
  `\eta \in (0, 0.494)`, `r_s \in [0.02, 0.2)` (`main.tex:148`).
- Balls `\mathrm{B}_r(v_i)` in the tubular body `\mathcal{B} = \bigcup_{i=1}^n \mathrm{B}_r(v_i)`
  are modeled as closed balls `Metric.closedBall (v i) r` so that `\mathcal{B}` lies in the 3D
  convex ring (`IsConvexRing`) where all four Hadwiger valuations are well-defined and
  boundary-touching self-contact loops are excluded from `IsSimpleTube`.
- The Metropolis Monte Carlo folding simulations, ground-state energy landscape sweeps, phase
  diagrams, and empirical knot-classification plots in `main.tex` and `suppliementary_material.tex`
  are numerical experiments rather than mathematical theorems and are not formalized.
- For the paper's reference parameters `n = 101`, `e = 0.25`, `r_t = 1.00778` (`main.tex:272`),
  the exact ratio `(n - 1) e / r_t = 25 / 1.00778 \approx 24.8070` (printed as `24.8065` in
  `main.tex:272`) is bounded rigorously in `(24.806, 24.808)` by `scaleInvariantLength_paper_params`.

## Module Map

- **`Papers/arxiv-2412.20181.lean`**: Root umbrella module re-exporting `Defs`, `LensMeasures`, and
  `SimpleTubeMeasures`.
- **`Papers/arxiv-2412.20181/Defs.lean`**:
  - Morphometric valuations `morphometricV`, `morphometricA`, `morphometricC`, `morphometricX`
    (with `\mathrm{X} = 4\pi \chi`), closed-ball values, finite additivity, rigid-motion
    invariance, and simple-tube chain telescoping.
  - Solvation free energy `solvationFreeEnergy` (equation `eq:free_energy_solvation`), hard-sphere
    coefficients `hardSpherePressure`, `hardSphereSurfaceTension`, `hardSphereKappa`,
    `hardSphereKappaBar` (`main.tex:321-326`), simplified algebraic forms, and
    `hardSphereSolvationFreeEnergy`.
  - Geometric curve and tube predicates: `IsOpenEquilateralCurve`, `tubularBody`,
    `solventAccessibleBody`, `IsSimpleTube` (condition `cond:simple_tube_property`),
    `IsPhysicalArrangement`, `IsFullySolvated`, and `scaleInvariantLength`.
- **`Papers/arxiv-2412.20181/LensMeasures.lean`**:
  - Convex-body construction `lensConvexBody` for the intersection of two equal-radius closed balls
    in `ℝ³`.
  - Exact closed-form formulas for the 3D Hadwiger Euler characteristic
    (`hadwigerEuler3D_closedBall_inter_closedBall`), Lebesgue volume
    (`volume_real_closedBall_inter_closedBall_fin_three`), surface area
    (`three_mul_quermassintegralMixed_lens`), and integrated mean curvature
    (`four_mul_pi_mul_meanRadius_lens`), plus a concrete unit-ball witness
    (`lens_unitBalls_measures_witness`).
- **`Papers/arxiv-2412.20181/SimpleTubeMeasures.lean`**:
  - Component formulas `tubularBody_morphometricV`, `tubularBody_morphometricA`,
    `tubularBody_morphometricC`, `hadwigerEuler3D_tubularBody`, `tubularBody_morphometricX`, and
    the bundled Proposition `prop:embeddedMeasuresOfThreadedBead` (`embeddedMeasuresOfThreadedBead`).
  - Shape independence (`tubularBody_measures_eq_of_isSimpleTube`), constant solute volume for
    physical arrangements (`physicalArrangement_solute_volume_const`), baseline free energy
    `baselineSolvationFreeEnergy` and invariance for fully solvated curves
    (`fullySolvated_freeEnergy_eq_baseline`), and `scaleInvariantLength_paper_params`.
  - Hard-sphere coefficient sign theorems: `hardSpherePressure_pos`, `hardSphereSurfaceTension_neg`,
    `hardSphereKappa_pos`, `hardSphereKappaBar_sign_change_physiological`, and
    `hardSphereCoeffs_physiological_regime`.
  - Non-vacuity witnesses: collinear `straightChain`, non-collinear physical-but-not-fully-solvated
    `bentSimpleTubeChain`, and non-simple `rightAngleChain`.

## Reusable Integral-Geometry Foundations

- `PaperLib.Geometry.Integral.HadwigerEuler3D`: 3D Hadwiger Euler characteristic
  `IntegralGeometry.hadwigerEuler3D` on `IsConvexRing` via slicing and 2D Hadwiger Euler
  characteristic, with finite additivity, rigid-motion invariance, and closed-ball normalization.
- `PaperLib.Geometry.Integral.MorphometricValuations3D`: 3D Crofton surface area
  `IntegralGeometry.croftonSurfaceArea3D`, integrated mean curvature
  `IntegralGeometry.croftonMeanCurvature3D`, identification with mixed quermassintegrals and mean
  radius on convex bodies, rigid-motion invariance, and simple-tube chain telescoping.
