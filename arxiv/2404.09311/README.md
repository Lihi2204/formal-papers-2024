# A Nodal Based High Order Nonlinear Stabilization for Finite Element Approximation of Magnetohydrodynamics

Lean 4 formalization of the mathematical definitions, identities, remarks, and theorems from Tuan
Anh Dao and Murtazo Nazarov, *A nodal based high order nonlinear stabilization for finite element
approximation of Magnetohydrodynamics* (`arXiv:2404.09311v1`, staged preprint dated 2024-04-14).

## Formalization Notes

All source references below refer to the compiled LaTeX preprint `mhd2.tex` of `arXiv:2404.09311v1`
(staged date 2024-04-14).

### 1. Strict vs. Inclusive Patch Gradient Maximum in Scalar Viscosity (Appendix A)

- **Source location**: `mhd2.tex` (`arXiv:2404.09311v1`, 2024-04-14), Appendix A, equation
  `\label{eq:eps:scal}` (line 1239) versus the proof of Theorem A.1 (lines 1446–1465).
- **Note**: Equation `\label{eq:eps:scal}` writes the scalar first-order nodal
  viscosity with the strict exclusion $i \ne j$ in the gradient maximum:
  $$\varepsilon_i(q_h) = C_i m_i \|\mathbf{f}'(q_h^n)\|_{L^\infty(S_i)} \max_{i \ne j \in \mathcal{I}(S_i)} |\nabla \varphi_j|.$$
  In dimension $d = 1$, each interval cell has two vertices with equal gradient norms
  $|\nabla \varphi_0| = |\nabla \varphi_1| = |K|^{-1}$, so the strict and inclusive maxima agree
  identically (`Papers.arxiv_2404_09311.scalarNodalViscosity_eq_inclusive_dim_one`) and Theorem
  A.1 holds verbatim for `\label{eq:eps:scal}`
  (`Papers.arxiv_2404_09311.scalar_local_discrete_maximum_principle_dim_one`).
  However, in dimension $d \ge 2$, lines 1446–1465 of the proof of Theorem A.1 evaluate
  $\varepsilon_l$ for all $l \in \mathcal{I}(K)$ using the inclusive maximum
  $\max_{j \in \mathcal{I}(S_l)} |\nabla \varphi_j|$ (including $l = j$) in order to bound
  $\max_{j \in \mathcal{I}(K)} |\nabla \varphi_j|$ from below by every summand in
  $\sum_{l \in \mathcal{I}(K)} \varepsilon_l$. On an obtuse simplex $K$ in $d \ge 2$, a vertex $j$
  can have shape-function gradient norm $|\nabla \varphi_j|$ strictly exceeding the gradient norms
  of all other vertices in its patch $S_j$; when $l = j$, excluding $j$ from the maximum makes
  $\varepsilon_j$ strictly smaller than needed to dominate the convective term on $K$, yielding
  $b_{K,j} < 0$ and violating the discrete maximum principle.
- **Lean counterexample**:
  `Papers.arxiv_2404_09311.obtuseSingleTriMesh2D_strict_excl_violates_dmp` in
  `Papers/arxiv_2404_09311/ScalarDMP.lean`. On the nondegenerate 2D obtuse triangle
  `Papers.arxiv_2404_09311.SimplicialP1Mesh.obtuseSingleTriMesh2D` with vertices
  $(0, 0), (1, 0), (1/2, 1/4)$ (where
  $|\nabla \varphi_2| = 4 > \sqrt{5} = |\nabla \varphi_0| = |\nabla \varphi_1|$) and constant unit
  advection $\mathbf{f}(q) = (0, q)$ ($\mathbf{f}'(q) = (0, 1)$), there exists $\tau > 0$
  satisfying the CFL condition of Theorem A.1, and for every $\tau > 0$ the strict-exclusion
  viscosity `Papers.arxiv_2404_09311.scalarNodalViscosity` produces
  `offDiagCoeff ... 0 0 2 < 0` and, for initial nodal data $Q = (0, 0, 1)$, yields
  $Q^{n+1}_0 < 0 = \min_{j \in \mathcal{I}(S_0)} Q_j$.
- **Formalized statement**: Replacing $\max_{i \ne j \in \mathcal{I}(S_i)} |\nabla \varphi_j|$ by
  the inclusive patch maximum $\max_{j \in \mathcal{I}(S_i)} |\nabla \varphi_j|$ (matching line
  1446 of the paper's proof, formalized as
  `Papers.arxiv_2404_09311.scalarNodalViscosityInclusive`) establishes nonnegativity of all
  off-diagonal coefficients (`Papers.arxiv_2404_09311.offDiagCoeff_nonneg`) and proves the
  local, global, exact-inverse-CFL, and multi-step discrete maximum principles
  (`Papers.arxiv_2404_09311.scalar_local_discrete_maximum_principle`,
  `Papers.arxiv_2404_09311.scalar_global_discrete_maximum_principle`,
  `Papers.arxiv_2404_09311.scalar_local_discrete_maximum_principle_cfl_inv`,
  `Papers.arxiv_2404_09311.scalar_iterated_discrete_maximum_principle`).

### 2. Inverted Factor in the Printed MHD CFL Time-Step Formula (Section 3.2)

- **Source location**: `mhd2.tex` (`arXiv:2404.09311v1`, 2024-04-14), Section 3.2, equation
  `\label{eq:cfl}` (line 470), compared with Appendix A, Remark A.1, equation `\label{eq:cfl:scal}`
  (line 1539).
- **Note**: Equation `\label{eq:cfl}` prints
  $$\tau_n = \mathrm{CFL} \max_{i \in \mathcal{V}} \lambda_{\max,i}(\mathbf{U}_h^n) \Phi_i^{\mathbb{P}_1, \mathrm{fine}},$$
  which multiplies rather than divides by the inverse time scale
  $\max_i \lambda_{\max,i} \Phi_i^{\mathbb{P}_1, \mathrm{fine}}$ (speed divided by length), in
  contrast to the hyperbolic CFL time-step relation
  $$\tau_n = \frac{\mathrm{CFL}}{\max_{i \in \mathcal{V}} \lambda_{\max,i}(\mathbf{U}_h^n) \Phi_i^{\mathbb{P}_1, \mathrm{fine}}}$$
  matching $\tau \le \mathrm{CFL}\, h / \beta$ in Remark A.1.
- **Lean counterexample**:
  `Papers.arxiv_2404_09311.printedCflFormula_ne_cfl_mul_h_div_beta` in
  `Papers/arxiv_2404_09311/ScalarDMP.lean`. On any uniform 1D mesh
  `SimplicialP1Mesh.uniformIntervalMesh` of cell width $h > 0$ with constant wave speed
  $\beta > 0$ and $\mathrm{CFL} > 0$, `Papers.arxiv_2404_09311.printedCflFormula` evaluates to
  $\mathrm{CFL} \cdot (\beta / h)$ (distinct from $\mathrm{CFL} \cdot (h / \beta)$ whenever
  $\beta \ne h$), whereas `Papers.arxiv_2404_09311.inverseCflTimeStep` evaluates to
  $\mathrm{CFL} \cdot (h / \beta)$.

### Formalization Note on Notation in Section 2.2

In Section 2.2 (line 194 of `mhd2.tex`), $a := \gamma p / \rho$ is written where $a^2 = \gamma p / \rho$
is used in the magnetosonic speed formula on lines 181–191 ($a^2 + (\mathbf{B} \cdot \mathbf{B}) / \rho$).
In `Papers/arxiv_2404_09311/MHDSystem.lean`, `Papers.arxiv_2404_09311.acousticSpeedSq` represents
$a^2 = \gamma p / \rho$ directly, under which the magnetosonic discriminant is nonnegative and
$0 \le c_s \le |b| \le c_f$
(`Papers.arxiv_2404_09311.slowSpeed_le_abs_alfvenSpeed_le_fastSpeed`).

## Source & Attribution

- **Title**: *A nodal based high order nonlinear stabilization for finite element approximation of
  Magnetohydrodynamics*
- **Author(s)**: Tuan Anh Dao, Murtazo Nazarov
- **Copyright**: Copyright © 2024 Tuan Anh Dao, Murtazo Nazarov (retained by the authors under
  CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2404.09311](https://arxiv.org/abs/2404.09311)
  (`arXiv:2404.09311v1`, staged source dated 2024-04-14; `arXiv math.NA` (2024))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 formalization modules in
  `Papers/arxiv_2404_09311.lean` and `Papers/arxiv_2404_09311/*.lean`, together with this
  `README.md`, are an AI-generated mathematical formalization adapted from the
  source preprint above. Mathematical definitions, remarks, and proofs were translated and
  formalized in Lean 4, with two minor statement discrepancies documented and repaired in
  `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope

- **Formalized mathematical content**:
  - Ideal MHD conserved variables, equation of state, symmetric Maxwell stress tensor, directional
    flux, classical PDE predicate, eight characteristic wave speeds (`0 ≤ c_s ≤ |b| ≤ c_f`),
    maximal eigenvalue identity, weak and strong Brackbill–Barnes divergence cleaning, slip
    boundary projection, domain `L²` relative divergence error norm, domain `L^∞` Schlieren
    indicator, and benchmark initial-data profiles (with exact divergence-free verification for
    smooth vortex, Orszag–Tang, Kelvin–Helmholtz, and MHD Blast).
  - Conforming simplicial `P₁` meshes (`SimplicialP1Mesh`) and arbitrary-degree (`k ≥ 1`) Lagrange
    meshes (`ConformingLagrangeMesh`) on genuine `Affine.Simplex` cells in
    `EuclideanSpace ℝ (Fin d)`, Bos's principal-lattice `P_k` nodal basis, Kronecker delta, and
    partition of unity, consistent and lumped mass matrices (`m_i = ∑_j m_{ij}`), nodal mesh
    quality, Guermond–Nazarov viscous bilinear form, semi-discrete `P₁` and `P_k` viscous MHD
    Galerkin formulations, first-order nodal viscosity and Lax–Friedrichs scaling (Remark 3.1),
    elliptic-smoothed residual projection, residual smoothness indicator and parameter-free
    `L^∞(Ω)` normalization, composite four-field residual viscosity bounds, 1D linear advection
    residual scaling (Remark 3.2), explicit Runge–Kutta mass-matrix stage solvability and update,
    Algorithm 1 single-step transition (`IsAlgorithm1Step`) with discrete Brackbill–Barnes
    Poisson/gradient projection, and concrete 1D `P_k` (`P_2`, `P_3`) multimesh witnesses proving
    exact node coincidence and `k`-independent interior viscosity `(1 / 2) * λ_{max,i} / h`.
  - Appendix A scalar conservation laws: Guermond–Nazarov equilateral stiffness integral identity
    (Lemma A.1), chain-rule flux divergence identity, vertex-average affine viscosity integration,
    nodal viscosity estimate, convex-combination representation and partition-of-unity sum-to-one
    property, Local, Global, Semi-Discrete Galerkin Forward-Euler, and Iterated Discrete Maximum
    Principles (Theorem A.1) with 1D and 2D nonlinear Burgers mesh witnesses, CFL rewriting and
    quasi-uniform CFL values `1/2, 1/3, 1/4` (Remark A.1), and edge-based viscosity sharpness bound
    (Remark A.2).
- **Empirical benchmark boundary**: Section 4 floating-point simulation runs, empirical convergence
  rate tables, and Athena reference plots are computational experiments rather than mathematical
  theorems and lie outside the formal theorem scope.

## Module Structure

| Source section | Lean module | Main contents |
|:--- |:--- |:--- |
| Sections 1, 2.2, 2.3, 3.3, 4.1–4.6 | `Papers/arxiv_2404_09311/MHDSystem.lean` | Ideal MHD conserved `State`, velocity, pressure, Maxwell stress, directional flux, `SolvesIdealMHD`, magnetosonic wave speeds (`0 ≤ c_s ≤ \|b\| ≤ c_f`), maximal eigenvalue theorem, weak/strong divergence cleaning, slip projection, domain `L²` relative divergence norm, domain `L^∞` Schlieren indicator, benchmark initial profiles |
| Sections 2.1, 3, Appendix A | `Papers/arxiv_2404_09311/SimplicialMesh.lean` | Conforming `P₁` (`SimplicialP1Mesh`) and degree-`k` (`ConformingLagrangeMesh`) simplicial meshes, patches, barycentric shape functions and gradients (`0 < shapeGradNorm`), consistent/lumped mass matrices (`m_i = ∑_j m_{ij} = ∑ \|K\|/(d+1)`), mesh quality `ϰ_i ≥ 1`, `patchGradIndicator`, `nodalViscosityConst`, Guermond–Nazarov viscous bilinear form |
| Sections 2.1, 3.1, Appendix A | `Papers/arxiv_2404_09311/MeshExamples.lean` | Concrete 1D `uniformIntervalMesh` (`cellVol = h`, `meshQuality = 1`, `shapeGradNorm = h⁻¹`, `J_K ∘ J_Kᵀ = h² • id`, interior `lumpedMass = h` and `nodalViscosityConst = 1/(2h)`), 2D `unitSquareTwoTriMesh` on `[0, 1]²`, and 2D `obtuseSingleTriMesh2D` |
| Sections 3.1.1, 3.1.2, 3.2, 3.4 | `Papers/arxiv_2404_09311/NodalViscosity.lean` | Viscous `P₁` MHD Galerkin form, `localMaxWaveSpeed`, `mhdLocalMaxWaveSpeed`, `firstOrderNodalViscosity` (coarse `P₁` and `P_k`), Remark 3.1 Lax–Friedrichs scaling, `smoothedResidualBilinear`, `smoothnessIndicator ∈ [0, 1]`, parameter-free `L^∞(Ω)` `residualNormalization > 0`, `residualNodalViscosity_bounds`, Remark 3.2 advection scaling, `IsMassRKStageSolution` unique solvability, `explicitRKStep`, boundary/divergence post-processing, CFL comparison |
| Sections 2.1, 3, 3.1.2, 3.2, 3.4 | `Papers/arxiv_2404_09311/LagrangeMultimesh.lean` | Cellwise `P_k` (`k ≥ 1`) Lagrange basis (`cellShape`, Kronecker delta, partition of unity `sum_cellShape_univ`), `evalOnCell`, `gradOnCell`, `consistentMass`/`lumpedMass` (`lumpedMass_eq_sum_consistentMass`), `P_k` `viscousForm`/`mhdViscousForm`/`SolvesViscousMHDGalerkin`, `SolvesMHDSmoothedResidualProjection`, `P_k` `residualNormalization` and composite `mhdResidualViscosity`, discrete Brackbill–Barnes `SolvesDivCleaningPoisson`/`SolvesGradientProjection`, `IsAlgorithm1Step` and invariants/satisfiability, and 1D `P_k` (`P_2`, `P_3`) multimesh witnesses (`uniformIntervalLagrangeMesh`, `uniformIntervalFineMesh`) proving node coincidence and `k`-independent `(1/2) λ_{max,i} / h` viscosity |
| Appendix A | `Papers/arxiv_2404_09311/ScalarScheme.lean` | Scalar conservation law, chain-rule flux divergence identity `∇·f(q_h) = f'(q_h)·∇q_h`, compact-supremum `cellFluxSup` / `patchFluxSup` / `meshFluxSup` / `intervalFluxSup`, `scalarNodalViscosity` and `scalarNodalViscosityInclusive` (and 1D equality), `scalarEulerUpdate`, `eq_scalarEulerUpdate_iff`, `diagCoeff`, `offDiagCoeff`, convex-combination decomposition, and sum-to-one identity |
| Appendix A (Lemma A.1, Theorem A.1, Remarks A.1–A.2) | `Papers/arxiv_2404_09311/ScalarDMP.lean` | Viscosity upper bound, `diagCoeff_nonneg`, `offDiagCoeff_nonneg`, Local, Global, Exact-Inverse-CFL, Semi-Discrete Galerkin Forward-Euler, 1D, and Multi-Step Discrete Maximum Principles (Theorem A.1), Remark A.1 CFL equivalence and `1/2, 1/3, 1/4`, Remark A.2 edge-based viscosity bound, 1D/2D nonlinear Burgers witnesses, and 2D obtuse-simplex formalization note counterexample |
| Umbrella export | `Papers/arxiv_2404_09311.lean` | Public re-export of all seven modules in `namespace Papers.arxiv_2404_09311` |

Reusable regular equilateral simplex, Guermond–Nazarov stiffness-integral, and simplicial affine
quadrature foundations live in `PaperLib/NumericalAnalysis/FiniteElement/EquilateralSimplex.lean`
and `PaperLib/NumericalAnalysis/FiniteElement/SimplexQuadrature.lean`.
