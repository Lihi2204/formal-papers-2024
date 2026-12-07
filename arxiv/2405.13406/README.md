# Smirnov-decompositions of vector fields (`arXiv:2405.13406`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Alberto Rodríguez-Arenas and Jochen Wengenroth,
*"Smirnov-decompositions of vector fields"*, `arXiv:2405.13406` (`math.FA`, 2024),
compiled from `SmirnovDecomposition-arxiv.tex` (1,402 compiled lines).

## Source & Attribution

- **Title**: *Smirnov-decompositions of vector fields*
- **Author(s)**: Alberto Rodríguez-Arenas, Jochen Wengenroth
- **Copyright**: Copyright © 2024 Alberto Rodríguez-Arenas, Jochen Wengenroth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.13406 (`arXiv:2405.13406v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2405_13406` on canonical `Mathlib` carriers
(`EuclideanSpace ℝ (Fin n)`, `MeasureTheory.VectorMeasure`, `MeasureTheory.SignedMeasure`,
and `TestFunction`).

| Paper Item (`SmirnovDecomposition-arxiv.tex`) | Lean Declaration (`Papers.arxiv_2405_13406.*`) | Module |
| --- | --- | --- |
| §2 (`L202–255`): $n$-dimensional charge $\mu$, variation measure $\lvert\!\lvert\mu\rvert\!\rvert$, total variation $\mathrm{var}(\mu)$ | `Charge`, `totalVar`, `coordSignedMeasure` | `Defs.lean` |
| §2 (`L257–266`): Polar decomposition $\mu = f \cdot \lvert\!\lvert\mu\rvert\!\rvert$ with $\|f\| = 1$ | `exists_polarDensity` | `ChargeProperties.lean` |
| §2 (`L268–272`): Dual variation characterization on open sets $E \subseteq \mathbb{R}^n$ | `variation_real_open_eq_sSup` | `DualAndCurveCharges.lean` |
| §2 (`L273–280`): Distributional divergence $\mathrm{div}(\mu) = 0$ and $\mathrm{div}(\mu) = \sigma$ | `euclidGradient`, `IsDivFree`, `HasSignedMeasureDiv`, `IsMeasureDiv` | `Defs.lean` |
| §2 (`L289–312`): $1$-Lipschitz curve space $K_\ell$, curve charge $[\gamma]$, length $L(\gamma)$, and $\mathrm{var}([\gamma]) \le L(\gamma)$ | `CurveSpace`, `curveExt`, `curveLength`, `curveCharge`, `curveCharge_variation_le`, `totalVar_curveCharge_le_curveLength` | `Defs.lean`, `DualAndCurveCharges.lean` |
| §2 (`L315–318`): Equivalence $\mathrm{var}([\gamma]) = L(\gamma) \iff \lvert\!\lvert[\gamma]\rvert\!\rvert(A) = \int_{\gamma^{-1}(A)} \|\dot{\gamma}\|\,d\lambda^1$ | `totalVar_curveCharge_eq_curveLength_iff` | `DualAndCurveCharges.lean` |
| §2 (`L320–325`): Divergence of curve charge $\mathrm{div}([\gamma]) = \delta_{\gamma(0)} - \delta_{\gamma(\ell)}$ | `curveCharge_grad_pair`, `hasSignedMeasureDiv_curveCharge` | `DualAndCurveCharges.lean` |
| §2 (`L335–345`): One-point compactification $\hat{K}_\ell = \overline{I(K_\ell)}$, dichotomy, and compactness | `onePointSphereEquiv`, `CompactCurveSpace`, `instCompactSpaceCompactCurveSpace`, `compactCurveSpace_eq_range_or_const` | `CurveCompactness.lean` |
| §2 (`L346–360`): Weak curve decomposition, Riemann–Stieltjes approximation, and Borel measurability | `IsCurveDecomp`, `IsVariationDecomp`, `tendsto_riemannStieltjesSum`, `measurable_curveCharge_pair`, `measurable_curveCharge_variation` | `Defs.lean`, `CurveMeasurability.lean` |
| **Theorem 2.1** (`L366–373`): Smirnov decomposition of divergence-free charges | `exists_smirnov_decomp_of_isDivFree`, `exists_smirnov_decomp_and_endpoints_of_isDivFree` | `DivFreeDecomp.lean` |
| **Theorem 2.2** (`L375–380`): Characterization of charges with signed-measure divergence | `isMeasureDiv_iff_exists_curveDecomp`, `isMeasureDiv_iff_forall_curveDecomp`, `exists_smirnov_decomp_of_isMeasureDiv`, `exists_smirnov_decomp_of_hasSignedMeasureDiv` | `MeasureDivDecomp.lean` |
| **Theorem 2.3** (`L386–392`): Havin–Smirnov free approximation theorem | `havinSmirnov_approx`, `havinSmirnov_of_isTotallyDisconnected` | `HavinSmirnov.lean` |
| **Proposition 3.1** (`L629–632`): Liouville's theorem for flows of linearly bounded $C^1$ vector fields | `liouville_measure_invariant`, `liouville_measure_invariant_of_isLinearlyBounded`, `exists_isGlobalFlow_of_isLinearlyBounded` | `Liouville.lean` |
| **Proposition 3.2** (`L1081–1087`): Endpoint marginal identities $\lvert\!\lvert\mu\rvert\!\rvert = \ell (e_0)_{\#}\nu = \ell (e_\ell)_{\#}\nu$ | `exists_smirnov_decomp_and_endpoints_of_isDivFree` | `DivFreeDecomp.lean` |
| §4 (`L1176–1336`): Dimension lift $\mu^+ = (\mu \otimes (\delta_0 - \delta_\ell), -\mathrm{div}(\mu) \otimes \lambda^1|_{[0,\ell]})$ and strip verticality | `liftChargeDiv`, `isDivFree_liftChargeDiv`, `HasStripVerticalSlope`, `piProjCurve` | `SignedMeasureProd.lean`, `CurveStrip.lean` |

## Joint Non-Vacuity Witnesses

`Papers/arxiv_2405_13406/HavinSmirnov.lean` includes unconditional non-degenerate witnesses
for all three main theorems:

- `Papers.arxiv_2405_13406.havinSmirnov_twoPoint_witness`: exhibits $M = \{0, e_1\} \subseteq \mathbb{R}^2$,
  non-constant continuous data $(f, f_{\mathrm{vec}})$, and a smooth compactly supported approximant
  $\psi \in \mathscr{D}(\mathbb{R}^2)$ within $1/4$ (Theorem 2.3).
- `Papers.arxiv_2405_13406.nonzero_isDivFree_squareLoop_witness`: constructs a nonzero
  divergence-free closed square-loop charge $\mu \ne 0$ in $\mathbb{R}^2$ and its Smirnov curve
  decomposition (Theorem 2.1 and Proposition 3.2).
- `Papers.arxiv_2405_13406.nonzero_hasSignedMeasureDiv_segment_witness`: constructs a single
  segment charge $\mu \ne 0$ in $\mathbb{R}^2$ with nonzero signed-measure divergence
  $\delta_0 - \delta_{e_1/2} \ne 0$ and its Smirnov curve decomposition (Theorem 2.2).

## Module Structure

- `Papers/arxiv_2405_13406.lean` — Root export module re-exporting all submodules.
- `Papers/arxiv_2405_13406/Defs.lean` — Charges, total variation, pairings, distributional divergence, $1$-Lipschitz curves, and weak/variation decompositions.
- `Papers/arxiv_2405_13406/ChargeProperties.lean` — Algebra of signed integrals and pairings, variation finiteness, and polar decomposition.
- `Papers/arxiv_2405_13406/DualAndCurveCharges.lean` — Dual open-set variation formula, curve charge integration, equation `\label{eom}`, and curve divergence.
- `Papers/arxiv_2405_13406/CurveMeasurability.lean` — Riemann–Stieltjes approximations and Borel measurability of curve pairings and variation measures.
- `Papers/arxiv_2405_13406/CurveCompactness.lean` — Stereographic one-point compactification $\hat{K}_\ell$, Arzelà–Ascoli compactness, and continuity of curve pairings on $\hat{K}_\ell$.
- `Papers/arxiv_2405_13406/KernelConvolution.lean` — Smooth positive Lorentz-type product mollifiers, normalized unit vector fields, and weak* approximation.
- `Papers/arxiv_2405_13406/Liouville.lean` — Global ODE flows for linearly bounded $C^1$ vector fields and Liouville's invariance theorem.
- `Papers/arxiv_2405_13406/DivFreeDecomp.lean` — Proofs of Theorem 2.1 and Proposition 3.2.
- `Papers/arxiv_2405_13406/SignedMeasureProd.lean` — Product construction $\mu^+ = (\mu \otimes (\delta_0 - \delta_\ell), -\mathrm{div}(\mu) \otimes \lambda^1|_{[0,\ell]})$ on $\mathbb{R}^{n+1}$ and divergence-freeness of $\mu^+$.
- `Papers/arxiv_2405_13406/CurveStrip.lean` — Verticality of decomposition curves in the strip $\mathbb{R}^n \times (0, \ell)$ and base-slice projection to $\mathbb{R}^n \times \{0\}$.
- `Papers/arxiv_2405_13406/MeasureDivDecomp.lean` — Proof of Theorem 2.2.
- `Papers/arxiv_2405_13406/HavinSmirnov.lean` — Proof of Theorem 2.3, totally disconnected corollary, and joint non-vacuity witnesses.

## Formalization Notes

All compiled mathematical definitions, lemmas, propositions, and theorems in
`SmirnovDecomposition-arxiv.tex` (`arXiv:2405.13406`)
hold as stated and have been formalized without modification.
