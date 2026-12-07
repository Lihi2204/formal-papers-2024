# Unisolvence of Kansa Collocation for Elliptic Equations by Polyharmonic Splines with Random Fictitious Centers (`arXiv:2410.03279`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maryam Mohammadi, Alvise Sommariva, and Marco Vianello's preprint *"Unisolvence of Kansa collocation for elliptic equations by polyharmonic splines with random fictitious centers"* (`arXiv:2410.03279`, `elliptic4.tex`).

## Source & Attribution

- **Title**: *Unisolvence of Kansa collocation for elliptic equations by polyharmonic splines with random fictitious centers*
- **Author(s)**: Maryam Mohammadi, Alvise Sommariva, Marco Vianello
- **Copyright**: Copyright © 2024 Maryam Mohammadi, Alvise Sommariva, Marco Vianello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.03279 (`arXiv:2410.03279v1`, submitted 2024-10-04; `elliptic4.tex` lines 1–562); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) and `formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

Every mathematical definition, differential identity, proof step, theorem, and analytical PDE test setup in `elliptic4.tex` (`arXiv:2410.03279`) is formalized under standard Lean axioms:

- **Second-order elliptic operator and mixed boundary conditions** (`Collocation.lean`): non-divergence elliptic differential operator $\mathcal{L} u(P) = \sum_{i,j=1}^d c_{ij}(P) \partial^2_{x_i x_j} u(P) + \langle \nabla u(P), \vec{b}(P) \rangle + \rho(P) u(P)$, pointwise ellipticity `IsEllipticOn`, normal derivative $\partial_\nu u = \langle \nabla u, \vec{\nu} \rangle$, disjoint boundary partitions $\partial \Omega = \Gamma_1 \cup \Gamma_2$, and mixed/pure-Dirichlet/pure-Neumann boundary operators `boundaryOp`.
- **Polyharmonic splines, scale transformations, and radial calculus** (`Collocation.lean`): Thin-Plate Splines ($\phi(r) = r^k \log r$, even $k \ge 4$, order $m = k/2 + 1$) and Radial Powers ($\phi(r) = r^k$, odd $k > 2$, order $m = \lceil k/2 \rceil$ with `rpOrder_eq_natCeil`), unification $k \ge 3$, scale homogeneity/transformation laws (`phsProfile_mul_of_rp`, `phsProfile_mul_of_tps`), global $C^2(\mathbb{R}^d)$ regularity, off-center/off-diagonal real-analyticity, univariate `deriv` bridges (`deriv_phsProfile_div_eq_polyharmonicDivR`, `deriv_deriv_phsProfile_sub_div_eq_polyharmonicSecondDiff`), literal coordinate Hessian/gradient/normal-derivative identities (`fderiv_fderiv_phsKernel_apply_deriv`, `gradient_phsKernel_deriv`, `normalDeriv_phsKernel_deriv`), elliptic operator evaluation (`ellipticOp_phsKernel`), and the $(N_I + N_B) \times (N_I + N_B)$ collocation matrix `kansaMatrix`.
- **Induction base, Laplace expansions, center non-analyticity, and Kansa basis linear independence** (`InductiveStep.lean`): base case $N_I = 0, N_B = 1$ with exact RP/TPS Dirichlet and Neumann zero-locus characterizations, auxiliary matrices $K_I(A)$ and $K_B(A)$ with last-column Laplace expansions (`det_kansaInternalAuxMatrix_eq`, `det_kansaBoundaryAuxMatrix_eq`), the reversed-drift operator identity $\mathcal{L} \phi_A(P) = \mathcal{L}_A^{\ominus} \phi_A(P)$ (`ellipticOp_phsKernel_eq_reversed`), off-center real-analyticity and elementary center non-analyticity of $A \mapsto \mathcal{L}\phi_A(P)$ and $A \mapsto \mathcal{B}\phi_A(Q)$, linear independence of the $N_I + N_B$ Kansa collocation functionals (`linearIndependent_kansaBasis`), and Lebesgue-nullity of the auxiliary determinant zero sets $Z(F)$ and $Z(G)$ whenever $\det(K_N) \neq 0$.
- **Theorem 1, sharp Neumann-normal characterization, and unique $C^2(\mathbb{R}^d)$ collocation solvability** (`Main.lean`): almost-sure invertibility (`kansaMatrix_ae_isUnit`) and probability-$1$ nonsingularity for arbitrary open $\Omega \subseteq \mathbb{R}^d$ ($d \ge 2$), arbitrary $N_I, N_B \ge 0$ (including `N_B + 1 ≥ 1`), and independent random centers with Lebesgue-absolutely-continuous laws, `HasPDF` instances, measurable densities, and infinite sequences $\{A_i\}_{i \in \mathbb{N}}$ with integrable densities $\sigma_i \in L^1_+(\mathbb{R}^d)$ (`kansaMatrix_prob_det_ne_zero_of_l1_sequence`), together with the necessary-and-sufficient condition $\vec{\nu}(Q_m) \neq 0$ on Neumann nodes (`kansaMatrix_prob_det_ne_zero_iff_neumann_normal_ne_zero`) and almost-sure unique $C^2(\mathbb{R}^d)$ BVP collocation solvability (`kansaInterpolant_solves_bvp`, `kansaMatrix_ae_existsUnique_sol`).
- **Section 3 PDE test problems, RMSE, uniform tensorial grids, and witnesses** (`Examples.lean`): the unit square $\Omega = (0, 1)^2$, independent uniform box perturbations $A_j = Y_j + \mathrm{Unif}((-\delta, \delta)^2)$, root mean square error `collocationRMSE` with exact vanishing characterizations, Test problem 1 (Poisson, pure Dirichlet) and Test problem 2 (convection-diffusion with $\vec{b} = (1, 1)$ and mixed vertical-Dirichlet / horizontal-Neumann boundary conditions) with exact analytical solution $u(x_1, x_2) = \sin(2\pi x_1) + \cos(2\pi x_2)$, probability-$1$ nonsingularity for TPS ($k = 4, 6$) and RP ($k = 3, 5$) on both general node sets and $(n + 2) \times (n + 2)$ uniform tensorial grids (`testProblem1_tensorGrid_nonsingular`, `testProblem2_tensorGrid_nonsingular`, covering $N = 121, 441, 961, 1681$ for $n = 9, 19, 29, 39$), concrete $5 \times 5$ ($\delta = 1/100$) solvability witnesses, and the joint non-vacuity witness `nonvacuity_kansaMatrix_ae_isUnit`.

## Module Structure & Source Correspondence

| Module | Source Correspondence (`elliptic4.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2410_03279.lean` | Umbrella re-export | Re-exports `Collocation`, `InductiveStep`, `Main`, `Examples` |
| `Papers/arxiv_2410_03279/Collocation.lean` | Section 2, lines 87–164 (`\label{cdr}`, $K_N$) | `ellipticOp`, `IsEllipticOn`, `normalDeriv`, `IsBoundaryPartition`, `boundaryOp`, `IsTPSOrder`, `IsRPOrder`, `rpOrder_eq_natCeil`, `phsProfile_mul_of_rp`, `phsProfile_mul_of_tps`, `fderiv_fderiv_phsKernel_apply_deriv`, `kansaMatrix` |
| `Papers/arxiv_2410_03279/InductiveStep.lean` | Section 2, lines 174–286 (base case, $K_I(A)$, $K_B(A)$, $\mathcal{L}_A^\ominus$, basis independence, $Z(F), Z(G)$) | `kansaMatrix_base_zero_one_ae_isUnit`, `kansaInternalAuxMatrix`, `kansaBoundaryAuxMatrix`, `det_kansaInternalAuxMatrix_eq`, `det_kansaBoundaryAuxMatrix_eq`, `ellipticOp_phsKernel_eq_reversed`, `linearIndependent_kansaBasis`, `volume_det_kansaInternalAuxMatrix_eq_zero_of_det_ne_zero` |
| `Papers/arxiv_2410_03279/Main.lean` | Section 2, lines 165–287 (Theorem 1, $L^1_+$ sequences, sharp normal criterion, $C^2$ solvability) | `kansaMatrix_ae_isUnit`, `kansaMatrix_prob_det_ne_zero`, `kansaMatrix_hasPDF_and_prob_det_ne_zero_of_density`, `kansaMatrix_prob_det_ne_zero_of_l1_sequence`, `kansaMatrix_prob_det_ne_zero_iff_neumann_normal_ne_zero`, `kansaInterpolant`, `kansaMatrix_ae_existsUnique_sol` |
| `Papers/arxiv_2410_03279/Examples.lean` | Section 3, lines 293–460 (Test problems 1 & 2, $\Omega = (0, 1)^2$, RMSE, tensorial grids, witnesses) | `unitSquare`, `boxPerturbProbMeasure`, `collocationRMSE`, `exactTestSolution`, `tensorInteriorNodes`, `tensorBoundaryNodes`, `testProblem1_tensorGrid_nonsingular`, `testProblem2_tensorGrid_nonsingular`, `exists_nonsingular_witness_in_box`, `nonvacuity_kansaMatrix_ae_isUnit` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build \
  'Papers.arxiv_2410_03279.Collocation' \
  'Papers.arxiv_2410_03279.InductiveStep' \
  'Papers.arxiv_2410_03279.Main' \
  'Papers.arxiv_2410_03279.Examples'
lake exe module-system 'Papers.arxiv_2410_03279'
lake exe axioms --module 'Papers.arxiv_2410_03279'
```

## Formalization Notes

Source checked: `elliptic4.tex` (`arXiv:2410.03279`, lines 1–562).

None.
