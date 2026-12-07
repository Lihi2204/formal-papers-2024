# Periodically Forced Nonlinear Oscillatory Acoustic Vacuum (`arXiv:2401.14227v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in Makrina Agaoglou, Michal Feckan, Michal
Pospisil, Vassilis M. Rothos, and Alexander F. Vakakis, *Periodically Forced Nonlinear Oscillatory
Acoustic Vacuum* (`arXiv:2401.14227v1`, *Axioms* 2018, 7(4), 69).

## Source & Attribution

- **Title**: *Periodically Forced Nonlinear Oscillatory Acoustic Vacuum*
- **Author(s)**: Makrina Agaoglou, Michal Feckan, Michal Pospisil, Vassilis M. Rothos, Alexander F. Vakakis
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2401.14227 (`arXiv:2401.14227v1`); DOI: https://doi.org/10.3390/axioms7040069; Axioms 2018, 7(4), 69
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, coordinate reductions, unperturbed exact solutions, Melnikov
integral evaluations, asymptotic limits, and both main persistence results (`Theorem 1` and
`Corollary 1` in `P7.tex`) are formalized and proved with zero
`sorry` strictly inside `namespace Papers.arxiv_2401_14227`.

One minor copy-paste typesetting discrepancy in the printed intermediate Jacobian matrices inside
the proof of `Corollary 1` (`P7.tex:531, 544, 553`) is recorded in
[Formalization Notes](#formalization-notes); all theorem statements and determinant values hold as stated.
Section 1 (Introduction), Section 5 (Discussion), and the illustrative phase-portrait figures
contain no additional theorem statements beyond Sections 2–4.

## Module Overview

All declarations live in `namespace Papers.arxiv_2401_14227` and are exported through
[`Papers/arxiv_2401_14227.lean`](Papers/arxiv_2401_14227/):

- [`Defs.lean`](Papers/arxiv_2401_14227/Defs.lean): discrete Laplacian matrix `latticeMatrix`, modal frequencies
  `modeFreq` and sine basis `modeVec`, two-mode ODE vector field `twoModeVectorField`, slow field
  `unpertSlowField`, first integral `firstIntegral`, exact solutions `slowTheta`/`slowDelta` and
  `unpertOrbit`, action-angle coordinates `aaTheta`/`aaDelta`, asymptotic profiles
  `asympTheta`/`asympDelta`, perturbation terms `g11`–`g32`, and Melnikov functions
  `melnikovM1`/`melnikovM2`/`melnikovBar11`–`melnikovBar22`/`melnikovTilde`/`melnikovJacobianDet`.
- [`LatticeModel.lean`](Papers/arxiv_2401_14227/LatticeModel.lean): Section 2 spectral and modal decomposition (`eq.6`,
  `eq.6b`, `eq.6c`, single-mode NNM reduction, modal rescaling) and Section 3 complex-to-polar
  and resonant coordinate transformations (`eq.28` to `eq.29`).
- [`UnperturbedFlow.lean`](Papers/arxiv_2401_14227/UnperturbedFlow.lean): Section 3 time rescaling (`eq.29a` ↔ `eq.32`),
  conservation of `firstIntegral`, exact periodic solutions (`sol1`, `eq.34c`), quadrature and
  period integrals, half-period symmetries, and the action-angle pushforward to `eq.29`.
- [`MelnikovIntegrals.lean`](Papers/arxiv_2401_14227/MelnikovIntegrals.lean): Section 4 Melnikov reductions (`m1`, `m2`,
  `m4`), finite-`ρ` time-reversal symmetry factorization (`melnikovBar11 = A₁₁ cos β₁`, etc.),
  `ρ → ∞` limits (`eq.34d`), exact closed-form asymptotic integrals, dominated convergence,
  asymptotic bifurcation algebra (`bif2`), and the Jacobian typesetting-discrepancy counterexample.
- [`PicardFlow.lean`](Papers/arxiv_2401_14227/PicardFlow.lean): comoving action-angle Picard residual, explicit
  nilpotent-linearization inverse, smooth parametric flow `γ`, three-component bifurcation map `Φ`,
  periodic-orbit lifting via `ODE.exists_isNonautPeriodicODESol_of_eq_endpoint`, and uniform
  proximity estimates.
- [`MainTheorems.lean`](Papers/arxiv_2401_14227/MainTheorems.lean): `Theorem 1` (`theorem_periodic_persistence`),
  `Corollary 1` (`corollary_asymptotic_periodic_oscillations`), and concrete unconditional
  non-vacuity witnesses at `k = 1, P = 1`.

## Main Source-to-Lean Correspondence (`arXiv:2401.14227v1`)

| Source item (`P7.tex`) | Lean declaration (`Papers.arxiv_2401_14227`) |
| :--- | :--- |
| Section 2, `eq.6`–`eq.6c` (`P7.tex:130-198`) | `latticeMatrix_mulVec_modeVec`, `inner_modeVec_self`, `inner_modeVec_ne`, `singleMode_nnm_reduction`, `forced_modal_projection`, `modal_rescaling_eq` |
| Section 3, `eq.28`–`eq.29` (`P7.tex:215-262`) | `complexSlowFlow_to_polar`, `polar_to_rhoThetaDelta`, `resonant_reduction_eq29` |
| Section 3, `eq.32`, `sol1`, `eq.34c` (`P7.tex:264-372`) | `hasDerivAt_firstIntegral_of_slowEq`, `hasDerivAt_slowSolution`, `integral_tau2_eq`, `period_integral_eq`, `unpertOrbit_isNonautPeriodicODESol` |
| Section 4, `m1`–`m4`, `eq.34d` (`P7.tex:386-512`) | `melnikovM1_eq_integral`, `melnikovM_zero_iff_melnikovBar_zero`, `integral_asymp_M11`–`integral_asymp_M22`, `tendsto_melnikovBar11_atTop`–`tendsto_melnikovBar22_atTop`, `tendsto_melnikovTilde_atTop` |
| Theorem 1 (`th1`, `P7.tex:459-461`) | `theorem_periodic_persistence` (with `melnikovTilde_eq_zero_of_con1`) |
| Corollary 1 (`co1`, `P7.tex:515-559`) | `corollary_asymptotic_periodic_oscillations` (with `asympBif_solutions_iff`, `asympBif_jacobianDet_branch1`, `asympBif_jacobianDet_branch2`) |

## Formalization Notes

Target source: `P7.tex` (`arXiv:2401.14227v1`).

### 1. Extraneous `\cos\beta_1` factor in printed bifurcation equation (`bif2`) and Jacobian matrices (`P7.tex:531, 544, 553`)

- **Location**: `P7.tex:531`, `P7.tex:544`, `P7.tex:553` (inside the proof of Corollary 1, `co1`, `arXiv:2401.14227v1`).
- **Discrepancy**: Substituting the exact asymptotic Melnikov component
  $\bar M_{21}(\beta_1, \infty) = \frac{4(4k^2+3)\cos\beta_1}{(16k^4-40k^2+9)P}$ (`P7.tex:494`) into
  $\sin\Gamma\,\bar M_{21}(\beta_1,\infty) + \cos\Gamma\,\bar M_{22}(\beta_1,\infty) = 0$ gives
  $$
  \frac{4(4k^2+3)}{(16k^4-40k^2+9)P}\sin\Gamma\cos\beta_1
  - \frac{8k(4k^2-5)}{(16k^4-40k^2+9)P}\cos\Gamma\sin\beta_1 = 0.
  $$
  In `P7.tex:531`, the factor $\cos\beta_1$ is printed twice in the first term
  ($\frac{4(4k^2+3)\cos\beta_1}{(16k^4-40k^2+9)P}\sin\Gamma\cos\beta_1$), and the same duplicate
  factor $\cos\beta_{1,0}^\infty$ is carried into the $(2,1)$ entry of the first Jacobian matrix
  (`P7.tex:544`) and the $(2,2)$ entry of the second Jacobian matrix (`P7.tex:553`).
  At a branch-2 zero where $\cos\beta_{1,0}^\infty = 0$, the literal printed matrix in
  `P7.tex:552-554` has zero $(2,2)$ entry and therefore does not have the determinant
  $\frac{32\sin^2\Gamma_\infty\sin^2\beta_{1,0}^\infty}{(4k^2-9)P^2}$ printed on `P7.tex:555`.
- **Formal counterexample**: `Papers.arxiv_2401_14227.erratum_printed_bif2_jacobian_branch2`
  (in `Papers/arxiv_2401_14227/MelnikovIntegrals.lean`) proves under standard Lean axioms that at
  $k = 1$, $P = 1$, $\Gamma_\infty = \pi/2$, $\beta_{1,0}^\infty = \pi/2$, the literal printed
  matrix of `P7.tex:552-554` has determinant $128/225$, whereas the right-hand side of `P7.tex:555`
  evaluates to $-32/5$.
- **Resolution**: Removing the duplicate $\cos\beta_1$ factor restores the true bifurcation system
  `asympBifMap`, whose coefficient determinant and both branch Jacobian determinants match
  `P7.tex:535`, `P7.tex:546`, and `P7.tex:555` verbatim (`asympBif_det_eq`,
  `asympBif_jacobianDet_branch1`, `asympBif_jacobianDet_branch2`), and `Corollary 1` (`co1`)
  holds unconditionally as stated (`corollary_asymptotic_periodic_oscillations`).
