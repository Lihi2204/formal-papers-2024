# Prescribing singularities of weak solutions of a nonlinear elliptic system in the plane

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bogdan Petraszczuk's paper on prescribing arbitrary compact singular sets
for bounded weak `W^{1,2}` solutions of Frehse's nonlinear planar elliptic system.

## Formalization Notes

Source: Bogdan Petraszczuk, *"Prescribing singularities of weak solutions of a nonlinear elliptic
system in the plane"*, `arXiv:2402.09224` (`main.tex`, published in
*Mathematische Zeitschrift*, 2025-09-16, DOI `10.1007/s00209-025-03851-2`).

### 1. Omitted integration-by-parts sign in the weak formulation

- **Source locations**: Lemma 3.2 and Equation (3.10) (`main.tex`, lines 284–290), and the
  intermediate finite-pole identity Equation (3.11) (`main.tex`, lines 348–361).
- **Note**: Throughout the paper, the classical system (Equations (1.1), (1.2), and (1.4)) is
  written with the positive Laplacian $\Delta u = \sum_{\alpha=1}^2 \partial_\alpha^2 u$ as
  $$\Delta u = F(u, \nabla u) = \left(-2|\nabla u|^2 \frac{u_1 + u_2}{1 + |u|^2},\; 2|\nabla u|^2 \frac{u_1 - u_2}{1 + |u|^2}\right),$$
  and the classical computation in Equations (3.3)–(3.4)
  confirms $\Delta u^N = F(u^N, \nabla u^N)$ on $\tilde B^N = B_r \setminus P^N$. By Green's first
  identity, integrating $\Delta u \cdot \phi = F(u, \nabla u) \cdot \phi$ against any
  $\phi \in C^\infty_0(B_r)$ introduces a minus sign:
  $$\int_{B_r} \nabla u \cdot \nabla \phi \, dx = -\int_{B_r} (\Delta u)\,\phi \, dx = -\int_{B_r} F(u, \nabla u)\,\phi \, dx.$$
  In line 349 of `main.tex`, the minus sign is omitted when rewriting $\mathrm{II}_k$ via the
  classical PDE on $\tilde B^N$, yielding the unsigned identity
  $$\int_{B_r} \nabla u \cdot \nabla \phi \, dx = \int_{B_r} F(u, \nabla u)\,\phi \, dx$$
  in Equation (3.10) (line 287) and Equation (3.11) (line 360). Because
  $F(u, \nabla u)$ is nonzero on open subsets of $B_r \setminus K$, this unsigned identity fails
  for smooth nonnegative test functions supported where a coordinate of $F(u, \nabla u)$ has
  constant sign.
- **Lean counterexamples** (`Papers/arxiv_2402_09224/Errata.lean`):
  - `Papers.arxiv_2402_09224.unsigned_weak_equation_sol_counterexample`: exhibits an
    infinite-pole geometric-weight solution $u = \mathrm{prescribedSingularitySol}\;a\;p$ on
    $B(0, 1/4)$ with $a_i = 2^{-i}$ ($a_0 = 1$), $p_0 = 0$, and injective poles
    $p_i \in \overline{B}(0, 1/32) \subset B(0, 1/4)$ satisfying all hypotheses of Lemmas 3.1
    and 3.2, together with a nonnegative $\phi \in C^\infty_0(B(0, 1/4))$ satisfying the signed
    weak equation while violating Equation (3.10).
  - `Papers.arxiv_2402_09224.unsigned_weak_equation_approx_counterexample`: refutes the
    unsigned finite-pole identity Equation (3.11) for $u^1$ on $B(0, 1/4)$ with $a \equiv 1$
    and $p \equiv 0$.
  - `Papers.arxiv_2402_09224.unsigned_weak_equation_frehseMap_counterexample`: refutes the
    unsigned weak equation for Frehse's 1973 map on $B(0, e^{-1})$.
- **Formalized statement**: `Papers.arxiv_2402_09224.IsWeakFrehseSolution`
  (`FrehseSystem.lean`) uses the signed weak formulation
  $$\int_\Omega Du(\nabla \phi)\,dx = -\int_\Omega \phi \cdot F(u, Du)\,dx$$
  for all $\phi \in \mathcal{D}(\Omega, \mathbb{R})$, which is equivalent to the distributional
  equation $\int_\Omega (\Delta \phi)\,u\,dx = \int_\Omega \phi \cdot F(u, Du)\,dx$
  (`IsWeakFrehseSolution.integral_laplacian_smul_eq`) and matches the classical equation
  $\Delta u = F(u, \nabla u)$ (`integral_fderiv_grad_eq_of_contDiffOn_of_laplacian_eq`). Using
  this signed weak equation, all results of the paper — finite-pole approximations
  (`isWeakFrehseSolution_prescribedSingularityApprox`), Frehse's map
  (`isWeakFrehseSolution_frehseMap`), Lemma 3.2
  (`isWeakFrehseSolution_prescribedSingularitySol`,
  `isWeakFrehseSolution_prescribedSingularitySol_geometric`), and Theorem 1.1
  (`exists_weakFrehseSolution_singularOn_and_smoothOn`) — hold unconditionally.

## Source & Attribution

- **Title**: *Prescribing singularities of weak solutions of a nonlinear elliptic system in the plane*
- **Author(s)**: Bogdan Petraszczuk
- **Copyright**: Copyright © 2025 Bogdan Petraszczuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.09224 (`arXiv:2402.09224v1`); DOI: https://doi.org/10.1007/s00209-025-03851-2; Mathematische Zeitschrift (2025-09-16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, lemmas, and theorems proved in
`arXiv:2402.09224` (`main.tex`):

- Frehse's quadratic-growth elliptic system $\Delta u = F(u, \nabla u)$ in the plane and its
  weak `W^{1,2}` formulation,
- Frehse's 1973 bounded origin-singular weak solution on $B(0, e^{-1})$,
- the multi-pole logarithmic potentials $f_N$, $f$, their finite-pole approximations $u^N$, and
  the infinite-pole limit $u = (\sin \log f, \cos \log f)$,
- **Lemma 3.1**: $u \in W^{1,2}(B(0, r), \mathbb{R}^2) \cap L^\infty$
  for positive geometric weight sequences (and more generally whenever
  $\sum_i a_i^{1/2} < \infty$ and $\sum_i a_i^{1/3} < \infty$),
- **Lemma 3.2**: $u^N$ and $u$ satisfy the weak elliptic system on
  $B(0, r)$ (with the standard Green's first identity sign; see `## Formalization Notes`),
- **Theorem 1.1**: for every $0 < r < e^{-1}$ and every compact subset
  $K \subseteq B(0, r) \subset \mathbb{R}^2$, there exists a bounded weak solution
  $u \in W^{1,2}(B(0, r), \mathbb{R}^2) \cap L^\infty$ of $\Delta u = F(u, \nabla u)$ that is
  $C^\infty$ and solves the system classically on $B(0, r) \setminus K$, while being essentially
  discontinuous at every point of $K$ (no function agreeing almost everywhere with $u$ on
  $B(0, r)$ is continuous at any $x \in K$).

All theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with no `sorry`s and no additional axioms. Contextual higher-dimensional survey
examples in Section 1 ($x / |x|$, Rivière's 3D harmonic map, Firoozye's example) and Question 1.2
(Rivière's open 3D problem) are background remarks in the paper rather than proved claims and are
outside the scope of this formalization.

## Module Structure & Source Correspondence

All declarations live in `namespace Papers.arxiv_2402_09224` and are re-exported by
`Papers/arxiv_2402_09224.lean`.

| Module | Paper Section / Statements | Main Declarations |
|:--- |:--- |:--- |
| `FrehseSystem.lean` | §1 (Equations (1.1), (1.2), (1.4)) | `frehseNonlinearity`, `IsWeakFrehseSolution`, `integral_fderiv_grad_eq_of_contDiffOn_of_laplacian_eq`, `isWeakFrehseSolution_zero` |
| `LogPotential.lean` | §1 (Equation (1.3)), §3 (Equations (3.1)–(3.4)) | `sinCosLogMap`, `frehseMap`, `logPotentialPartial`, `logPotential`, `prescribedSingularityApprox`, `prescribedSingularitySol`, `sq_hilbertSchmidtNorm_fderiv_sinCosLogMap`, `laplacian_prescribedSingularityApprox`, `laplacian_frehseMap` |
| `SobolevEstimate.lean` | §3 (Lemma 3.1, Equations (3.5)–(3.9)) | `integrableOn_inv_norm_sq_mul_log_rpow_ball`, `sq_hilbertSchmidtNorm_fderiv_approx_le_sum`, `sobolevDominator`, `integrableOn_sobolevDominator`, `memLp_prescribedSingularitySol`, `memLp_prescribedSingularityFDeriv`, `tendsto_lintegral_enorm_sub_fderiv_prescribedSingularityApprox` |
| `CapacityCutoff.lean` | §3 (Lemma 3.2 zero-capacity cutoffs $\zeta_i^k$, $\zeta^k$) | `logCapacityCutoff`, `contDiff_logCapacityCutoff`, `multiPoleCutoff`, `contDiff_multiPoleCutoff`, `tendsto_lintegral_one_sub_multiPoleCutoff`, `tendsto_lintegral_fderiv_multiPoleCutoff` |
| `WeakSolution.lean` | §1 (Frehse weak solution), §3 (Lemma 3.1, Lemma 3.2, Equation (3.11)) | `isWeakFrehseSolution_prescribedSingularityApprox`, `isWeakFrehseSolution_frehseMap`, `hasWeakFDerivOn_prescribedSingularitySol`, `isWeakFrehseSolution_prescribedSingularitySol`, `isWeakFrehseSolution_prescribedSingularitySol_geometric` |
| `PrescribedSingularities.lean` | §1 (Theorem 1.1), §3 (off-$K$ smoothness & essential discontinuity on $K$) | `harmonicOnNhd_logPotential`, `contDiffOn_prescribedSingularitySol`, `laplacian_prescribedSingularitySol`, `not_continuousAt_ae_eq_frehseMap`, `not_continuousAt_ae_eq_prescribedSingularitySol`, `exists_weakFrehseSolution_singularOn_and_smoothOn` |
| `Errata.lean` | §3 (Equations (3.10), (3.11)) | `unsigned_weak_equation_sol_counterexample`, `unsigned_weak_equation_approx_counterexample`, `unsigned_weak_equation_frehseMap_counterexample` |
