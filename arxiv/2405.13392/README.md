# Formalization of `arXiv:2405.13392v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sixin Zhang's *Local convergence of simultaneous min-max algorithms to
differential equilibrium on Riemannian manifold* (`arXiv:2405.13392v3`).

## Source & Attribution

- **Title**: *Local convergence of simultaneous min-max algorithms to differential equilibrium on Riemannian manifold*
- **Author(s)**: Sixin Zhang
- **Copyright**: Copyright © 2025 Sixin Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.13392 (`arXiv:2405.13392v3`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, propositions, lemmas, and theorems are placed strictly inside
`namespace Papers.arxiv_2405_13392`, stated on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers, and proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero external axioms:

- **Formalized**: All deterministic mathematical definitions, lemmas, propositions, and main
  theorems in Sections 2 and 3 (`def:intrinsic`, `def:intrinsicDNE`, `eq:symmRcrossgrad`,
  `prop:ex1dse_existence`, `prop:ex2dse_existence`, `prop:ex3dne_existence`, `thm:localcvg`,
  `thm:gdaloccvg`, `thm:gdaloccvgDNE`, `thm:gdaloccvgSGA`) together with their supporting
  appendices (Appendices B–L.2: coordinate `ChartDSE` and metric invariance, product-manifold
  implicit function theorem and local minimax ridge theorem, Whitehead convex normal balls and
  local bi-Lipschitz distance equivalence, retraction invariance of `DT*` and manifold Ostrowski
  theorem, Hurwitz spectral analyses and convergence rates for `τ`-GDA and Asymptotic `τ`-SGA,
  and Euclidean auto-differentiation detach identities).
- **Section 4 & Appendix M (Orthogonal WGAN models)**: The deterministic mathematical setup and
  regularity/Lipschitz guarantees (`smoothAbs`, `smoothReLU`, `smoothModulus`, Stiefel matrix
  and canonical-metric bridge, Gaussian WGAN discriminator/objective `C²` regularity, `1`-Lipschitz
  overlap-bounded `Conv2d` and Scattering CNN models, concrete `d = 5, p = 4` and MNIST Scattering
  CNN examples, and the WGAN `angle` quantity) are formalized in `WGAN.lean`. The heuristic
  stochastic discussion in Section 3.4 / Appendix L.3 and empirical neural-network training runs
  and plots in Section 4.1–4.2 / Appendices M.5–N contain no formal theorems and are out of scope.
- **Errata**: One minor factor-of-2 discrepancy in Appendix M.2 (`app:nonlin`) is documented with
  a compiling counterexample and verified repair in [Formalization Notes](#formalization-notes).

## Module Structure

| Module | Paper Sections | Contents |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2405_13392/Defs.lean) | Sec. 2.1–2.2 (`def:intrinsic`, `def:intrinsicDNE`, `eq:symmRcrossgrad`) | Operator positivity, partial gradients/Hessians, cross-gradient adjoint symmetry, intrinsic `IsDSE` and `IsDNE`, `IsDNE.isDSE` |
| [ChartDSE.lean](Papers/arxiv_2405_13392/ChartDSE.lean) | Sec. 2.1, App. B (`app:localdefDSE`) | Coordinate `ChartDSE`, Riemannian Gram-matrix relations, equivalence `isDSE_iff_chartDSE`, metric invariance `isDSE_iff_of_riemannianBundle` |
| [LocalMinimax.lean](Papers/arxiv_2405_13392/LocalMinimax.lean) | Sec. 2.1, App. C (`thm:imp`) | Product-manifold Implicit Function Theorem, `C¹` regularity of `gradY`, local strict minimax and ridge characterization |
| [Examples.lean](Papers/arxiv_2405_13392/Examples.lean) | Sec. 2.2, Apps. D–F | `ℝ^{d₁} × S^{d₂}` equilibrium families (`prop:ex1dse_existence`, `prop:ex2dse_existence`, `prop:ex3dne_existence`) |
| [Whitehead.lean](Papers/arxiv_2405_13392/Whitehead.lean) | Sec. 3.1, App. G | Geodesically convex normal balls, chart-to-Riemannian local bi-Lipschitz distance bounds, product-manifold specializations |
| [Ostrowski.lean](Papers/arxiv_2405_13392/Ostrowski.lean) | Sec. 3.1, App. G (`thm:localcvg`) | Smooth retractions, simultaneous update rule, `DT*` retraction independence, adapted norms, `ostrowski_manifold` |
| [SpectralGDA.lean](Papers/arxiv_2405_13392/SpectralGDA.lean) | Sec. 3.2, Apps. H, J | Matrix spectral radius, `gammaDot`, `AssumptionWorking`, `τ`-GDA DSE and DNE Hurwitz stability and linear-rate bounds |
| [SpectralSGA.lean](Papers/arxiv_2405_13392/SpectralSGA.lean) | Sec. 3.3, Apps. K.2–K.4 | Asymptotic `τ`-SGA block matrix `sgaAsympMatrix`, stability, eigenvalue bounds, explicit rate, threshold/rate comparisons vs `τ`-GDA |
| [Algorithms.lean](Papers/arxiv_2405_13392/Algorithms.lean) | Sec. 3.2–3.3, Apps. K, K.1, L.2 | `τ`-GDA, `τ`-SGA, and Asymptotic `τ`-SGA vector fields, skew-Jacobian orthogonality, `C²` regularity, `mgOp`/`msOp`, metric similarity, auto-diff detach |
| [Convergence.lean](Papers/arxiv_2405_13392/Convergence.lean) | Sec. 3.2–3.3 | Intrinsic spectral constants, orthonormal bridges, `thm_gdaloccvg`, `thm_gdaloccvgDNE`, `thm_gdaloccvgSGA`, `Examples.lean` convergence instantiations |
| [WGAN.lean](Papers/arxiv_2405_13392/WGAN.lean) | Sec. 4, App. M | Smooth non-linearities and App. M.2 counterexample, Stiefel metric/polar retraction bridge, Gaussian WGAN and Scattering CNN `1`-Lipschitz & `C²` theorems |
| [Papers/arxiv_2405_13392.lean](Papers/arxiv_2405_13392/) | Full paper | Public module export aggregating all 11 modules |

## Upstream Dependencies

- **Canonical carriers**: `Mathlib` manifolds (`ContMDiff`, `TangentSpace`, `ChartedSpace`, `IsManifold`), inner product spaces, matrices, and Bochner integrals; `TauCeti` Riemannian bundles, gradients, Hessians, covariant derivatives, geodesic exponential maps, round sphere (`TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic`), and Stiefel manifold (`TauCeti.Geometry.Manifold.Instances.Stiefel`); and `PaperLib` matrix fractional powers (`PaperLib.Analysis.Matrix.FractionalPower`), Rayleigh bounds (`PaperLib.Analysis.Matrix.RayleighBound`), generalized inverses (`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`), and Riemannian Newton (`PaperLib.Optimization.RiemannianNewton.Basic`).

## Formalization Notes

Discrepancies identified while formalizing Sixin Zhang, *Local convergence of simultaneous
min-max algorithms to differential equilibrium on Riemannian manifold* (`arXiv:2405.13392v3`,
source file `iclr2025_conference.tex`).

### 1. Second Derivative of the Smooth Absolute Value (Appendix M.2, line 2967)

- **Source location**: `iclr2025_conference.tex`, Appendix M.2
  (*Choice of smooth non-linearity*, line 2967, `arXiv:2405.13392v3`).
- **Discrepancy**: For the smooth approximation of the absolute value $\sigma(a) = \sqrt{a^2 + \varepsilon^2}$ ($\varepsilon \neq 0$), line 2967 states
  $$\sigma''(a) = \frac{\varepsilon^2}{2 (a^2 + \varepsilon^2)^{3/2}}.$$
  Differentiating $\sigma'(a) = a / \sqrt{a^2 + \varepsilon^2}$ yields
  $$\sigma''(a) = \frac{\varepsilon^2}{(a^2 + \varepsilon^2)^{3/2}}$$
  without the factor of $2$ in the denominator (the factor of $1/2$ instead applies to the smooth
  ReLU approximation $\sigma_{\mathrm{ReLU}}(a) = (a + \sqrt{a^2 + \varepsilon^2})/2$ on line 2971).
- **Lean counterexample**: `Papers.arxiv_2405_13392.smoothAbs_paper_secondDeriv_counterexample` in
  [WGAN.lean](Papers/arxiv_2405_13392/WGAN.lean) proves `deriv (deriv (smoothAbs 1)) 0 ≠ 1 ^ 2 / (2 * (0 ^ 2 + 1 ^ 2) ^ (3 / 2))`
  (with `deriv (deriv (smoothAbs 1)) 0 = 1`), and `smoothAbs_paper_secondDeriv_ne` proves the
  inequality for every $\varepsilon \neq 0$ and $a \in \mathbb{R}$.
- **Verified formulas in Lean**: `secondDeriv_smoothAbs`, `secondDeriv_smoothAbs_rpow`, and
  `secondDeriv_smoothReLU_rpow` in [WGAN.lean](Papers/arxiv_2405_13392/WGAN.lean) establish the exact second derivatives of
  both nonlinearities, as well as the global $C^\infty$ regularity (`contDiff_smoothAbs`,
  `contDiff_smoothReLU`) used in Section 4 and Appendix M.
