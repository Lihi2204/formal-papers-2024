# The Tempered Finite Element Method (`arXiv:2411.17564v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *The Tempered Finite Element Method* by Antoine Quiriny, Václav Kučera,
Jonathan Lambrechts, Nicolas Moës, and Jean-François Remacle (`arXiv:2411.17564v2`), under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Tempered Finite Element Method*
- **Author(s)**: Antoine Quiriny, Václav Kučera, Jonathan Lambrechts, Nicolas Moës, Jean-François Remacle
- **Copyright**: Copyright © 2026 Antoine Quiriny, Václav Kučera, Jonathan Lambrechts, Nicolas Moës, Jean-François Remacle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.17564 (`arXiv:2411.17564v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source scope**: Formalizes 100% of the compiled mathematical definitions, constructions,
  lemmas, theorems, corollaries, and remarks in `main.tex`
  (Sections 1–4 and Appendices A–B of `arXiv:2411.17564v2`, including Lemma 1 (`lem_circum`),
  Lemma 2 (`lem_Max_angle_cond`), Lemma 3 (`lem_Young`), Theorem 4 (`thm_FEM_modified`),
  Remark 1 (`rem_FEM_standard_D_eq_one`), Lemma 5 (`lem_opt`), Theorem 6
  (`thm_FEM_modified_band_opt`), Lemma 7 (`lem_circum_3D`), Lemma 8
  (`tendsto_bandStiffness_eq_mortarJumpForm`), Remark 2 (quadrature remark), Lemma 9
  (`lem_cont_sol`), Lemma 10 (`lem_quadrature`), Lemma 11 (`lem_interp_error_gamma_est1` /
  `lem_interp_error_gamma_est2`), Theorem 12 (`thm_FEM_zero`), Theorem 13 (`thm_FEM_zero_opt`),
  Theorem 14 (`thm_FEM_zero_opt2`), the Section 4.1 linear elasticity formulation, the
  Section 4.4 advection/SUPG Jacobian cancellation, and concrete non-vacuity witnesses on both the
  4-triangle thin-cap diamond mesh and the 3-triangle staggered mortar diamond mesh).
- **Computational experiments & formalization notes**: Sections 1, 2.2, and 4 report numerical PDE
  convergence plots, conditioning plots, and high-order/Navier–Stokes visual experiments (`TikZ`/PNG
  figures) which are experimental rather than deductive claims. Five minor equation discrepancies in
  `arXiv:2411.17564v2` are resolved with explicit counterexamples and proved sharp repairs in
  [Formalization Notes](#formalization-notes).

## Module Map

### Supporting `PaperLib` Foundations

| Module | Mathematical Content |
| :--- | :--- |
| `PaperLib/NumericalAnalysis/FiniteElement/SimplexW2Inf.lean` | Simplex affine coordinates, shape gradients, `W^{2,\infty}` and `H^2` local interpolation estimates |
| `PaperLib/NumericalAnalysis/FiniteElement/SimplexCircumradius.lean` | 2D/3D circumradius and minimal-altitude estimates (Lemma 1 and Lemma 7) |
| `PaperLib/NumericalAnalysis/FiniteElement/MaximumAngle.lean` | Babuška–Aziz maximum-angle interpolation estimate (Lemma 2) |
| `PaperLib/NumericalAnalysis/FiniteElement/SimplicialTrace.lean` | Trace inequalities and edge quadrature on simplicial faces |
| `PaperLib/NumericalAnalysis/FiniteElement/SobolevDivergence.lean` | Cellwise Green/divergence identities for Sobolev vector fields |
| `PaperLib/NumericalAnalysis/FiniteElement/ConformingMesh/Basic.lean` | Conforming simplicial triangulations on regular bounded open domains |
| `PaperLib/NumericalAnalysis/FiniteElement/ConformingMesh/P1Nodal.lean` | Conforming `P^1` finite element spaces and global nodal Lagrange interpolants |
| `PaperLib/NumericalAnalysis/FiniteElement/ConformingMesh/BoundaryTrace.lean` | Conforming `H^1_0` boundary traces and Dirichlet facet vanishing |
| `PaperLib/NumericalAnalysis/FiniteElement/ConformingMesh/VariationalForms.lean` | Symmetric coercive finite-dimensional variational forms and Lax–Milgram well-posedness |

### `Papers/arxiv-2411.17564/` Paper Modules

| Module | Mathematical Content |
| :--- | :--- |
| [Papers/arxiv-2411.17564.lean](Papers/arxiv_2411_17564/) | Barrel module re-exporting all 16 paper modules |
| [Basic.lean](Papers/arxiv_2411_17564/Basic.lean) | Young's inequality (`lem_Young`), 1D optimization helpers, conforming `P^1` space, weak Poisson problem, global Lipschitz lift |
| [LocalMapping.lean](Papers/arxiv_2411_17564/LocalMapping.lean) | Reference-to-physical triangle mapping, Jacobian `J`, local Laplace stiffness, tempered stiffness `(J / max J Jmin) • K`, advection & SUPG scaling |
| [StiffnessMatrix.lean](Papers/arxiv_2411_17564/StiffnessMatrix.lean) | Cap triangle cotangent stiffness spectrum, `f → 0⁺` asymptotics, finite-energy locking dichotomy, and Notes #1–3 counterexamples |
| [TemperedBand.lean](Papers/arxiv_2411_17564/TemperedBand.lean) | Band/bulk submesh split, tempered diffusion `d(x)`, discrete well-posedness, `lem_circum`, `lem_Max_angle_cond`, `lem_Young` |
| [BandErrorEstimate.lean](Papers/arxiv_2411_17564/BandErrorEstimate.lean) | Global-to-local Sobolev bridge, bulk/band seminorms, sharp `(1 - D)^2` bound, Remark 1 (`D = 1`), and Theorem 4 (`thm_FEM_modified`) |
| [BandConvergence.lean](Papers/arxiv_2411_17564/BandConvergence.lean) | Global affine band locking (Eq. (4)), Lemma 5 (`lem_opt`), Theorem 6 (`thm_FEM_modified_band_opt`), Note #4 witness, `J_{min,opt} ~ h^3`, `L^2` Fubini–Poincaré `O(h)` bound |
| [TetrahedralSlab.lean](Papers/arxiv_2411_17564/TetrahedralSlab.lean) | Lemma 7 (`lem_circum_3D`), 3D thin-slab Theorem 4 & Theorem 6 + `J_{min,opt} ~ h^4`, Section 4.1 plane-strain linear elasticity & von Mises stress |
| [DiamondMesh.lean](Papers/arxiv_2411_17564/DiamondMesh.lean) | Concrete 4-triangle conforming diamond triangulation with a thin cap element (`0 < ε ≤ 1 / 4`), angle/diameter/altitude bounds |
| [BandWitness.lean](Papers/arxiv_2411_17564/BandWitness.lean) | Quartic Dirichlet Poisson solution on the diamond and joint non-vacuity witness for Theorems 4 and 6 |
| [ZeroMeasureMortar.lean](Papers/arxiv_2411_17564/ZeroMeasureMortar.lean) | Orthogonal gradient decomposition, one-sided traces & jump `[f]_x`, staggered `MortarInterfaceMesh`, broken space `V_h^Γ`, piecewise affinity |
| [MortarLimit.lean](Papers/arxiv_2411_17564/MortarLimit.lean) | Limit mortar scheme (`IsMortarTFEMSolution`), `h̄ → 0⁺` cap stiffness convergence (Lemma 8), Babuška penalization & quadrature remark (Remark 2) |
| [BrokenMortarBridge.lean](Papers/arxiv_2411_17564/BrokenMortarBridge.lean) | Global Lipschitz lift, broken nodal interpolant `Π_h u`, broken `H^1`/`H^2` and interface `W^{1,∞}`/`W^{2,∞}` seminorms |
| [BrokenMortarGreen.lean](Papers/arxiv_2411_17564/BrokenMortarGreen.lean) | Continuous weak-solution broken Green identity (Lemma 9, `lem_cont_sol`) and composite trapezoidal quadrature upper bound (Lemma 10, `lem_quadrature`) |
| [MortarInterpolation.lean](Papers/arxiv_2411_17564/MortarInterpolation.lean) | Tangential `C^{1,1}` linear interpolation error estimates on `Γ`: Lemma 11 (`1/64`, sharp `1/30` remark, and `1/16`) |
| [ZeroMeasureConvergence.lean](Papers/arxiv_2411_17564/ZeroMeasureConvergence.lean) | Theorem 12 (`thm_FEM_zero`, sharp `3/32` and literal `3/16` quadrature bounds, Note #5), Theorem 13 (`thm_FEM_zero_opt`), Theorem 14 (`thm_FEM_zero_opt2`) |
| [MortarWitness.lean](Papers/arxiv_2411_17564/MortarWitness.lean) | Concrete 3-triangle staggered mortar diamond mesh and joint non-vacuity witness for Theorems 12–14 |

## Formalization Notes

This section records five minor statement discrepancies identified in the compiled LaTeX source of
Antoine Quiriny, Václav Kučera, Jonathan Lambrechts, Nicolas Moës, and Jean-François Remacle,
*The Tempered Finite Element Method* (`arXiv:2411.17564v2`, `main.tex`),
together with their formal counterexample witnesses and proved sharp repairs in `Papers.arxiv_2411_17564`.

All five discrepancies are minor algebraic/typographical slips; every main convergence theorem and
asymptotic scaling result in the paper holds under its intended formulation.

---

### 1. Missing `1 / 2` Prefactor in the Cotangent Stiffness Formula (Appendix A)

- **Location**: `main.tex:1132–1146` (Appendix A cotangent stiffness matrix), referencing the quadratic
  form `f(u_1, u_2, u_3) = (1/2) \sum_{i,j=1}^3 K_{ij} u_i u_j` (`main.tex:1126`).
- **Source statement**: Writes `[K]` as the unscaled cotangent matrix with entries `c_2 + c_3`, `-c_3`,
  etc., omitting the `1 / 2` prefactor required by `K_{ij} = \int_T \nabla\phi_i \cdot \nabla\phi_j\,\mathrm{d}x`.
- **Counterexample witness**: `Papers.arxiv_2411_17564.localLaplaceStiffness_ne_cotangentStiffnessMatrix_witness`
  (`StiffnessMatrix.lean`) on the non-degenerate right-isosceles cap triangle `(0, 0), (2, 0), (1, 1)`
  (`L_0 = 2`, `s = 1 / 2`, `f = 1 / 2`), where `localLaplaceStiffness T 2 2 = 1` while
  `cotangentStiffnessMatrix (1 / 2) (1 / 2) 2 2 = 2`.
- **Repaired formalization**: `Papers.arxiv_2411_17564.localLaplaceStiffness_capTriangle_eq_half_cotangentStiffnessMatrix`
  establishes `localLaplaceStiffness (capTriangle ...) = (1 / 2) • cotangentStiffnessMatrix s f`
  for all `L_0 > 0`, `s ∈ ℝ`, and `f > 0`, matching `localDirichletEnergy` with the `1 / 2`
  factor (`localDirichletEnergy_eq_half_dotProduct`).

### 2. Misidentified Eigenvector Index in the `f → 0⁺` Limit (`main.tex:290`)

- **Location**: `main.tex:290` (Section 1).
- **Source statement**: Writes `\lim_{f\to 0} {\bf v}_2 = (1 - s, s, -1)`, attributing to the
  soft mode `{\bf v}_2` (whose eigenvalue `\lambda_2 ~ 3f / (2(1 - s + s^2)) → 0`) the limit of
  the stiff mode `{\bf v}_3` (whose eigenvalue `\lambda_3 ~ 2(1 - s + s^2) / f → +∞`).
- **Counterexample witness**: `Papers.arxiv_2411_17564.not_tendsto_capMode2_limit_witness`
  (`StiffnessMatrix.lean`) at `s = 1 / 2`: `capMode2 (1 / 2) f 2 = 0` identically for all `f ∈ ℝ`,
  so `capMode2 (1 / 2)` cannot converge to `(1/2, 1/2, -1)`, whereas `capMode3 (1 / 2)` does.
- **Repaired formalization**: `Papers.arxiv_2411_17564.tendsto_f_smul_capMode2` proves
  `f • capMode2 s f → ![-1 - s, 2 - s, 2 * s - 1]` (matching the commented formula at
  `main.tex:282`) and `Papers.arxiv_2411_17564.tendsto_capMode3` proves
  `capMode3 s f → ![1 - s, s, -1]` as `f → 0⁺`, so the locking kernel `span {v_1, lim(f • v_2)}`
  coincides with `{u | dotProduct u ![1 - s, s, -1] = 0}` (`tendsto_capEnergyAt_dichotomy`).

### 3. Sign of `β` in the Stiff Mode Energy `e_3` (`main.tex:1207`)

- **Location**: `main.tex:1207` (Appendix A).
- **Source statement**: Writes `e_3 = ((c - \beta)/2) \|{\bf v}_3\|^2`, copying the `(c - \beta)/2`
  prefactor of `e_2` (`main.tex:1206`) instead of `\lambda_3 / 2 = (c + \beta)/2`.
- **Counterexample witness**: `Papers.arxiv_2411_17564.capMode3_energy_ne_sub_beta_witness`
  (`StiffnessMatrix.lean`) at `s = 1 / 2`, `f = 1 / 2`: the true mode energy is
  `cotangentModeEnergy (1 / 2) (1 / 2) (capMode3 (1 / 2) (1 / 2)) = 9 / 4` (`((c + \beta) / 2) \|{\bf v}_3\|^2`),
  whereas `((c - \beta) / 2) \|{\bf v}_3\|^2 = 3 / 4`.
- **Repaired formalization**: `Papers.arxiv_2411_17564.capTriangle_eigenpairs_orthogonality_and_energies`
  establishes `cotangentModeEnergy s f (capMode3 s f) = ((capCotSum s f + capBeta s f) / 2) * dotProduct (capMode3 s f) (capMode3 s f)`.

### 4. Placement of `C_c` Inside the Square Root in Theorem 6 (`main.tex:744, 778`)

- **Location**: `main.tex:744` and `main.tex:778` (Theorem 6, `thm_FEM_modified_band_opt`).
- **Source statement**: From `D_opt = \sqrt{4 |B| |u|_{W^{1,\infty}(B)}^2 / (6 |B| C_c^2 (h^4 / \bar{h}^2) |u|_{W^{2,\infty}(B)}^2)}`
  (`main.tex:778`), simplifies `\sqrt{4 / (6 C_c^2)}` as `\sqrt{2 / (3 C_c)}` rather than
  `(1 / C_c) \sqrt{2 / 3}`.
- **Counterexample witness**: `Papers.arxiv_2411_17564.bandOptD_literal_ne_argmin_witness`
  (`BandConvergence.lean`) with `C_c = FiniteElement.planarCircumradiusConst = 2√2 + 2 > 4`:
  the literal formula `bandOptDLiteral` differs strictly from the true `g(D)` minimizer `bandOptD`.
- **Repaired formalization**: `Papers.arxiv_2411_17564.thm_FEM_modified_band_opt` establishes
  Theorem 6 with the exact minimizer `bandOptD` (using `(1 / C_c) * Real.sqrt (2 / 3)`), and
  `Papers.arxiv_2411_17564.thm_FEM_modified_band_opt_literal_D` verifies that the literal formula
  `bandOptDLiteral` also yields `O(h)` convergence (with a slightly larger constant since `C_c > 1`).

### 5. Reverse Quadrature Citation and Coefficient `3 / 16` vs. `3 / 32` in Theorem 12 (`main.tex:1395–1400`)

- **Location**: `main.tex:1395–1400` (proof of Theorem 12 in Appendix B).
- **Source statement**: After proving the `L^2(\Gamma)` jump bound for `\|[u - \tilde{u}_h]\|_{L^2(\Gamma)}^2`,
  replaces `\|[u - \tilde{u}_h]\|_{L^2(\Gamma)}^2` on the left-hand side by
  `(h / 2) \sum_{x_i \in \Gamma} [u - \tilde{u}_h]_{x_i}^2` while citing Lemma 10,
  which bounds the `L^2(\Gamma)` integral above by the trapezoidal quadrature sum rather than the converse.
- **Repaired formalization**: Directly splitting the nodal error `[u - \tilde{u}_h]_{x_i} = [u - \Pi_h u]_{x_i} + [\xi_h]_{x_i}`
  with `(a + b)^2 ≤ 2a^2 + 2b^2` and applying `lem_interp_error_gamma_est1` (`1 / 64` coefficient)
  alongside the discrete `ξ_h` energy bound gives the sharp bound with coefficient `3 / 32`
  (`Papers.arxiv_2411_17564.thm_FEM_zero_quadrature_sharp`, which is the exact estimate used in
  Theorem 14 / `thm_FEM_zero_opt2` at `main.tex:1495`), from which the stated `3 / 16` bound
  (`Papers.arxiv_2411_17564.thm_FEM_zero_quadrature`) follows immediately since `3 / 32 ≤ 3 / 16`.
