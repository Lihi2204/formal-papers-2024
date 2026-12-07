# Formalization of `arXiv:2404.11872`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On length-preserving and area-preserving inverse curvature flow of planar curves with singularities* by Yunlong Yang, Yanwen Zhao, Jianbo Fang, and Yanlong Zhang (`arXiv:2404.11872`, DOI `10.1016/j.jde.2025.113517`).

## Scope

All compiled mathematical definitions, examples, lemmas, propositions, theorems, and corollaries of `l-convex-2.tex` are formalized without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only (zero custom axioms and zero external megatheorems).

One repairable discrepancy in the literal unnormalized presentation of Eq. (1.9) (missing the `\ell`-normalization `\beta / \ell` and `\int_0^{2\pi} \frac{\beta^2}{\ell}\,d\theta` required for reparametrization invariance when `\ell \not\equiv 1`) is documented in [Formalization Notes](#formalization-notes), accompanied by two formal counterexamples (`not_lengthPreserving_unnormalizedLengthModelFlow` and `not_tangentiallyEquivalent_unnormalizedAreaModelFlow`) and complete proofs of Theorems 1.1 and 1.3 for both the repaired gauge-invariant model flow (`thm1_1`, `thm1_2`) and the gauge-fixed unit-`\ell` flows Eqs. (3.1) and (4.1) (`thm1_1_unit`, `thm1_2_unit`).

Two minor typographical slips in proof prose of `l-convex-2.tex` do not affect any theorem statement and are handled cleanly in the formal proofs: `l-convex-2.tex:1024` writes `\lambda(t) = \frac{2\pi}{L}` where `\frac{L}{2\pi}` is meant, and `l-convex-2.tex:1149` drops the factor `2` in front of `\int_0^{2\pi} \beta_\theta^2\,d\theta` in `dV/dt` before `l-convex-2.tex:1167` uses the true coefficient `2` to derive `(\xi - 24) A_t`. In addition, Lemma 2.4 (formalized as `lem2_3` in `HeatSolver.lean`) is proved in generalized form without assuming uniform boundedness of `\lambda(t)`.

## Module Map

### Paper Modules (`Papers/arxiv_2404_11872/`)

All paper declarations reside strictly inside `namespace Papers.arxiv_2404_11872` and are re-exported by [`Papers/arxiv_2404_11872.lean`](Papers/arxiv_2404_11872/).

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | Section 1.1 Figure 1(A)–(D) and Remark 1.2 examples; `TendstoInCInfty`; flow predicates for Eqs. (2.1), (2.2), (1.9), (4.1), (3.1); frame evolution Eqs. (2.3)–(2.5); Section 2 Lemma 2.1 (`lem2_1`). |
| `Flows.lean` | Section 2 harmonic orthogonality (`lem2_2`, `lem_gd`), Steiner-point invariance, higher-order Wirtinger spectral gap (`eqn_gjgc`), higher-derivative `L²`/`L^∞` exponential decay, and Lemma 2.5 (`lem2_4`). |
| `HeatModes.lean` | Smooth half-line heat cutoff `heatCutoff`, rapid Fourier coefficient decay, and global `C^∞` Fourier heat-tail series `fourierHeatTail` on `ℝ × ℝ`. |
| `TangentialFlow.lean` | Smooth tangential diffeomorphism lifting Eq. (2.2) ↔ Eq. (2.1) via `TauCeti.flowOfLipschitz`, asymptotic `C^∞` convergence of tangential reparametrizations, and gauge-invariant conservation/monotonicity. |
| `HeatSolver.lean` | Explicit Fourier-heat global flow solvers for Lemma 2.4 (`lem2_3`), Eq. (4.1) (`exists_isLengthPreservingUnitFlow`), and Eq. (3.1) (`exists_isAreaPreservingUnitFlow`). |
| `AreaPreserving.lean` | Section 3 area-preserving unit-`\ell` flow Eq. (3.1): Lemma 3.1 (`jx_2`), Proposition 3.2 (`pro4_1`), Proposition 3.3 (`pro4_2`), Remark 3.4 (`remark_sec3_dLdt_tendsto_zero`), Lemma 3.5 (`lem4_3`), Lemma 3.6 (`lem_sdx`), and Proposition 3.7 (`jh2_sl`). |
| `AreaCounterexample.lean` | Counterexample on `p_0(\theta) = 5 + \frac{1}{2}\cos(2\theta)` refuting tangential equivalence for the literal unnormalized area-preserving model PDE (`not_tangentiallyEquivalent_unnormalizedAreaModelFlow`). |
| `LengthPreserving.lean` | Section 4 length-preserving unit-`\ell` flow Eq. (4.1): Lemma 4.1 (`jx_1`), Proposition 4.2 (`pro3_2`), Lemma 4.3 (`lem3_3`), Proposition 4.4 (`jh2_s2`), limit identities for `A`, `\int \beta^2`, `\int \beta_\theta^2`, and counterexample refuting length preservation for the literal unnormalized length-preserving model PDE (`not_lengthPreserving_unnormalizedLengthModelFlow`). |
| `ModelFlows.lean` | Lifting global existence and `C^∞` convergence to the gauge-invariant model flows (`exists_isLengthPreservingModelFlow`, `exists_isAreaPreservingModelFlow`) and headline Theorems 1.1 and 1.3 (`thm1_1`, `thm1_1_unit`, `thm1_2`, `thm1_2_unit`). |
| `GeometricInequalities.lean` | Section 5 geometric inequalities (`thm5_0`, `pro5_1`, `cor5_2`, `thm_j1`, `cor5_3`) and Section 1.2 inequalities (`eqn_in_0`–`eqn_in_3`) proved faithfully via monotone functionals `U`, `W`, `V` along Eq. (4.1). |

### Supporting Reusable Library Leaves (`PaperLib/`)

- `PaperLib/Analysis/Fourier/LowerHarmonics.lean`: lower-harmonic orthogonality `IsOrthogonalToLowerHarmonics` and Fourier-coefficient characterization.
- `PaperLib/Analysis/Fourier/HigherWirtinger.lean`: sharp higher-order Wirtinger inequalities with equality characterization and periodic Sobolev `L^∞` bounds.
- `PaperLib/Geometry/PlanarCurve/LegendreSupport.lean`: `\ell`-convex Legendre curves, closed unit-`\ell` Legendre curves, support function `p`, algebraic length `L`, algebraic area `A`, Steiner point, centered support function, and Fourier area series (built directly on `PaperLib/Geometry/PlanarCurve/{LegendreCurve,SupportFunction}.lean`).
- `PaperLib/Geometry/PlanarCurve/LegendreCircle.lean`: circle characterization (`IsLegendreCircle`), point characterization (`IsLegendrePoint`), and degree-`\le 2` support functions (`IsDegreeAtMostTwoSupportFun`, astroid parallels).

## Source-to-Lean Correspondence (`l-convex-2.tex`)

| Paper Item | Lean Declaration (`Papers.arxiv_2404_11872.*`) |
|:--- |:--- |
| Section 1.1 Figure 1(A)–(D) | `fig1_posArea_curve`, `fig1_zeroArea_curve`, `fig1_negArea_curve`, `fig1_astroid_curve` |
| Theorem 1.1 | `thm1_1`, `thm1_1_unit` (see also [Formalization Notes](#formalization-notes) & `not_tangentiallyEquivalent_unnormalizedAreaModelFlow`) |
| Remark 1.2 | `remark1_2_zeroAreaZeroLength`, `remark1_2_negAreaZeroLength` |
| Theorem 1.3 | `thm1_2`, `thm1_2_unit` (see also [Formalization Notes](#formalization-notes) & `not_lengthPreserving_unnormalizedLengthModelFlow`) |
| Section 1.2 Eqs. (1.10)–(1.13) | `eqn_in_0`, `eqn_in_1`, `eqn_in_2`, `eqn_in_3` |
| Section 2 Eqs. (2.3)–(2.5) | `eqn2_10`, `eqn2_11`, `eqn2_12` |
| Lemma 2.1 | `lem2_1` (`eqn2_6`, `eqn2_7`, `eqn2_8`, `eqn2_9`) |
| Lemma 2.2 | `lem2_2` |
| Corollary 2.3 | `lem_gd` |
| Lemma 2.4 | `lem2_3`, `exists_isNonlocalUnitFlow` |
| Lemma 2.5 | `lem2_4`, `eqn_gjgc`, `lem2_4_L2` |
| Lemma 3.1 | `jx_2` |
| Proposition 3.2 | `pro4_1` |
| Proposition 3.3 | `pro4_2`, `pro4_2_step1` |
| Remark 3.4 | `remark_sec3_dLdt_tendsto_zero` |
| Lemma 3.5 | `lem4_3` |
| Lemma 3.6 | `lem_sdx` |
| Proposition 3.7 | `jh2_sl` |
| Lemma 4.1 | `jx_1` |
| Proposition 4.2 | `pro3_2` |
| Lemma 4.3 | `lem3_3` |
| Proposition 4.4 | `jh2_s2` |
| Theorem 5.1 | `thm5_0` |
| Proposition 5.2 | `pro5_1` |
| Corollary 5.3 | `cor5_2` |
| Theorem 5.4 | `thm_j1` |
| Corollary 5.5 | `cor5_3` |

## Formalization Notes

Source: Yunlong Yang, Yanwen Zhao, Jianbo Fang, and Yanlong Zhang, *On length-preserving and area-preserving inverse curvature flow of planar curves with singularities* (`arXiv:2404.11872v1`, `l-convex-2.tex`, DOI `10.1016/j.jde.2025.113517`).

### 1. Reparametrization-invariance normalization in Eq. (1.9) (`l-convex-2.tex:254-259`, `270-283`, `300-304`, `605-612`, `911-913`, `922-930`, `1023-1024`)

In Section 1.2 (`l-convex-2.tex:254-259`), the model evolution system Eq. (1.9) is written with normal speed `f = \beta - \lambda(t)` and nonlocal terms `\lambda(t) = \frac{1}{L}\int_0^{2\pi}\beta^2\,d\theta` (area-preserving) and `\lambda(t) = \frac{L}{2\pi}` (length-preserving). Sections 2–4 (`l-convex-2.tex:426-441`, `605-612`, `911-913`, `922-930`, `1023-1024`) assert that adding a tangential vector field reduces Eq. (1.9) equivalently to the gauge-fixed unit-`\ell` flows Eqs. (3.1) and (4.1), while preserving algebraic area (respectively, algebraic length).

Under a general orientation-preserving reparametrization `\tilde{\theta} = \varphi(\theta)` with `\varphi' > 0`, the curvature pair transforms as `\tilde{\ell} = \ell \varphi'` and `\tilde{\beta} = \beta \varphi'`. Consequently:

- Because Eq. (1.9) has `\partial_t \nu = -\frac{\beta f'}{\ell^2 + \beta^2}\mu`, `\ell(\theta, t)` does not remain identically `1` for non-circular initial data even when `\ell(\theta, 0) = 1`.
- The unnormalized expressions `\beta` and `\int_0^{2\pi} \beta^2\,d\theta` are not invariant under reparametrization, whereas the normalized inverse curvature `\beta / \ell` and `\int_0^{2\pi} \frac{\beta^2}{\ell}\,d\theta` are invariant (and coincide with `\beta` and `\int_0^{2\pi} \beta^2\,d\theta` in the unit gauge `\ell \equiv 1`).

As a result, the literal unnormalized PDE Eq. (1.9) with `f = \beta - \lambda(t)` is neither tangentially equivalent to Eqs. (4.1)/(3.1) nor length-/area-preserving for non-circular `\ell`-convex Legendre curves.

### Formal Counterexamples (Standard Lean Axioms)

Consider the smooth closed `\ell`-convex Legendre curve `\gamma_0` with support function
$$p_0(\theta) = 5 + \frac{1}{2}\cos(2\theta),$$
which satisfies every standing and local hypothesis of Theorems 1.1 and 1.3 (`\ell(\theta, 0) = 1`, strictly positive curvature function `\beta_0(\theta) = 5 - \frac{3}{2}\cos(2\theta) \ge \frac{7}{2} > 0`, algebraic length `L_0 = 10\pi > 0`, and algebraic area `A_0 = \frac{197}{8}\pi > 0`):

- **Length-preserving literal Eq. (1.9) fails to preserve algebraic length**:
  - Initial-data witness: `Papers.arxiv_2404_11872.isClosedUnitLegendreCurve_unnormalizedLengthCounterexampleCurve` (`Papers/arxiv_2404_11872/LengthPreserving.lean`).
  - Disproof: `Papers.arxiv_2404_11872.not_lengthPreserving_unnormalizedLengthModelFlow` (`Papers/arxiv_2404_11872/LengthPreserving.lean`) proves that no solution of the literal unnormalized length-preserving PDE (`IsUnnormalizedLengthModelFlow`) starting from `\gamma_0` preserves algebraic length on `[0, +\infty)`. Specifically, differentiating `L'(t) = \int_0^{2\pi} \ell(\beta - L_0 / (2\pi))\,d\theta` at `t = 0` yields `L''(0) = +\int_0^{2\pi} \frac{\beta_0 (\beta_0')^2}{1 + \beta_0^2}\,d\theta > 0`.

- **Area-preserving literal Eq. (1.9) fails tangential equivalence to Eq. (3.1)**:
  - Initial-data witness: `Papers.arxiv_2404_11872.unnormalizedAreaCounterexample_invariants` (`Papers/arxiv_2404_11872/AreaCounterexample.lean`), verifying `IsClosedUnitLegendreCurve`, `L_0 = 10\pi > 0`, and `A_0 = \frac{197}{8}\pi > 0`.
  - Disproof: `Papers.arxiv_2404_11872.not_tangentiallyEquivalent_unnormalizedAreaModelFlow` (`Papers/arxiv_2404_11872/AreaCounterexample.lean`) proves that no smooth orientation-preserving tangential reparametrization of any solution of the unit-`\ell` area-preserving flow Eq. (3.1) starting from `\gamma_0` satisfies the literal unnormalized area-preserving PDE (`IsUnnormalizedAreaModelFlow`).

### Adjusted formulation

Replacing the unnormalized normal speed `f = \beta - \lambda(t)` by the reparametrization-invariant normal speed
$$f = \frac{\beta}{\ell} - \lambda(t),$$
with `\lambda(t) = \frac{1}{L}\int_0^{2\pi}\frac{\beta^2}{\ell}\,d\theta` for the area-preserving flow (`IsAreaPreservingModelFlow`) and `\lambda(t) = \frac{L}{2\pi}` for the length-preserving flow (`IsLengthPreservingModelFlow`), restores exact tangential equivalence with the unit-`\ell` gauge-fixed flows Eqs. (3.1) and (4.1) (where `\ell \equiv 1`, so `\beta/\ell = \beta` and `\int \frac{\beta^2}{\ell}\,d\theta = \int \beta^2\,d\theta`), exact conservation of algebraic area and length, and full global existence and `C^\infty` convergence to a circle:

- Amended Theorem 1.1: `Papers.arxiv_2404_11872.thm1_1` (gauge-invariant Eq. (1.9)) and `Papers.arxiv_2404_11872.thm1_1_unit` (gauge-fixed Eq. (3.1)).
- Amended Theorem 1.3: `Papers.arxiv_2404_11872.thm1_2` (gauge-invariant Eq. (1.9)) and `Papers.arxiv_2404_11872.thm1_2_unit` (gauge-fixed Eq. (4.1)).
- Tangential lifting and gauge-invariant conservation: `Papers.arxiv_2404_11872.isAreaPreservingModelFlow_of_isAreaPreservingUnitFlow`, `Papers.arxiv_2404_11872.isLengthPreservingModelFlow_of_isLengthPreservingUnitFlow`, `Papers.arxiv_2404_11872.IsAreaPreservingModelFlow.area_const_and_length_antitone`, and `Papers.arxiv_2404_11872.IsLengthPreservingModelFlow.length_const_and_area_monotone` (`Papers/arxiv_2404_11872/TangentialFlow.lean`).

## Source & Attribution

- **Title**: *On length-preserving and area-preserving inverse curvature flow of planar curves with singularities*
- **Author(s)**: Yunlong Yang, Yanwen Zhao, Jianbo Fang, Yanlong Zhang
- **Copyright**: Copyright © 2025 Yunlong Yang, Yanwen Zhao, Jianbo Fang, Yanlong Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.11872 (`arXiv:2404.11872v1`); DOI: https://doi.org/10.1016/j.jde.2025.113517; *Journal of Differential Equations*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
