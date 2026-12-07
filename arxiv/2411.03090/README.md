# Formalization of arXiv:2411.03090v1: Adjoint Lattice Kinetic Scheme for Topology Optimization in Fluid Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulation, Adjoint Lattice Kinetic Scheme (ALKS)
variational sensitivity derivation, boundary least-squares solver, benchmark functionals, and memory
complexity comparisons in **arXiv:2411.03090v1**, built in Lean under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below target the compiled source `main.tex` of
Yuta Tanabe, Kentaro Yaji, and Kuniharu Ushijima, *Adjoint lattice kinetic scheme for topology
optimization in fluid problems* (`arXiv:2411.03090v1`).

### 1. Missing Velocity Factor in Streaming Spatial Shift (Eqs. (18)–(19))

- **Source location**: Section 2.4 (`arXiv:2411.03090v1`), Eqs. (18)–(19).
- **Note**: Eqs. (18) and (19) write $f_i(\mathbf{x}, t + \Delta t) = f_i^{\mathrm{eq}}(\mathbf{x} - \Delta x, t)$ and $g_i(\mathbf{x}, t + \Delta t) = g_i^{\mathrm{eq}}(\mathbf{x} - \Delta x, t)$, omitting the discrete lattice velocity $\mathbf{c}_i$ in the spatial shift. The preceding BGK equations (Eqs. (11) and (13)) evaluate at $\mathbf{x} + \mathbf{c}_i \Delta x$, and the immediately following macroscopic updates (Eqs. (20)–(22)) correctly use $\mathbf{x} - \mathbf{c}_i \Delta x$.
- **Formalization**:
  - Counterexample (`Papers/arxiv_2411_03090/LKS.lean`): `Papers.arxiv_2411_03090.erratum_lbef2_shift_mismatch` and `Papers.arxiv_2411_03090.erratum_lbef2_no_vel_indep_shift` prove on `d2q9` that no velocity-independent shift $s$ can invert $\mathbf{x} \mapsto \mathbf{x} + \Delta x \, \mathbf{c}_i$ across all $i \in \{0, \dots, 8\}$ when $\Delta x \neq 0$.
  - Amended statement (`Papers/arxiv_2411_03090/LKS.lean`): `Papers.arxiv_2411_03090.lks_streaming_reduction` and `Papers.arxiv_2411_03090.lks_thermal_streaming_reduction` prove the exact reduction with shift $\mathbf{x} - \Delta x \, \mathbf{c}$.

### 2. Omitted Lattice Weight in Thermal Source Step (Eq. (14))

- **Source location**: Section 2.3 (`arXiv:2411.03090v1`), Eq. (14).
- **Note**: Eq. (14) writes $g_i(\mathbf{x}, t + \Delta t) = g_i^*(\mathbf{x}, t + \Delta t) + \Delta x Q(\mathbf{x}, t + \Delta t)$ without the quadrature weight $w_i$, whereas the hydrodynamic forcing step (Eq. (12)), the thermal discrete-velocity Boltzmann equation (Appendix A), and the Lagrangian (Appendix A) include $w_i$. Summing Eq. (14) over $Q$ directions scales the macroscopic temperature source increment by $Q$ (e.g., $9 \Delta x Q$ on D2Q9 instead of $\Delta x Q$).
- **Formalization**:
  - Counterexample (`Papers/arxiv_2411_03090/LKS.lean`): `Papers.arxiv_2411_03090.erratum_lbeg_ex_missing_weight` and `Papers.arxiv_2411_03090.erratum_lbeg_ex_counterexample` evaluate `paperLiteralThermalExtStep` on `d2q9`, showing `macroTemp = 9` at `Δx = 1, Q = 1` versus `1` for the weighted step.
  - Amended statement (`Papers/arxiv_2411_03090/LKS.lean`): `Papers.arxiv_2411_03090.lbmThermalExtStep` includes `S.weight i`, and `Papers.arxiv_2411_03090.macroTemp_lbmThermalExtStep` proves `macroTemp (lbmThermalExtStep S gStar dx Qsrc) = macroTemp gStar + dx * Qsrc`.

### 3. Nonlinear Diffusive Flux in Printed Thermal Equilibrium (Eq. (24))

- **Source location**: Section 2.4 (`arXiv:2411.03090v1`), Eq. (24).
- **Note**: Eq. (24) writes $g_i^{\mathrm{eq}} = w_i T \bigl(1 + 3 c_{i\alpha} u_\alpha + \Delta x B_\gamma \frac{\partial T}{\partial x_\alpha} c_{i\alpha}\bigr)$, placing $\Delta x B_\gamma (\partial T / \partial x_\alpha) c_{i\alpha}$ inside the factor $T$. This yields a first moment $T u_\alpha + \frac{1}{3}\Delta x B_\gamma T \frac{\partial T}{\partial x_\alpha}$ corresponding to temperature-dependent diffusivity $T K_\gamma$ rather than the linear diffusivity $K_\gamma$ in Eq. (26), and differentiating with respect to $(T, B_\gamma)$ introduces extra factors of $T$ and an additional $\Delta x B_\gamma \langle \tilde{\mathbf{q}}, \nabla T \rangle$ term absent from the sensitivity formula (Eq. (28)), the adjoint thermal equilibrium (Eq. (35)), and the thermal boundary residual (Appendix A).
- **Formalization**:
  - Counterexample (`Papers/arxiv_2411_03090/LKS.lean`): `Papers.arxiv_2411_03090.erratum_geq2_nonlinear_flux_mismatch` (via `sum_vel_mul_paperLiteralLksThermalEq` and `deriv_paperLiteralLksThermalEq_pairing`) exhibits a `d2q9` configuration at `T = 2` where the literal formula gives diffusive flux `2 / 3` rather than `1 / 3` and has a nonzero extra `T`-derivative pairing term.
  - Amended statement (`PaperLib/NumericalAnalysis/LatticeBoltzmann/Equilibrium.lean` and `Papers/arxiv_2411_03090/LKS.lean`): `lksThermalEq` uses the additive gradient term `w_i (T (1 + 3 ⟨c_i, u⟩) + Δx B ⟨c_i, ∇T⟩)`, recovering linear diffusive flux (`sum_vel_mul_lksThermalEq`) and matching Eq. (28), Eq. (35), and the thermal boundary residual in Appendix A (`deriv_lksThermalEq_pairing`).

### 4. Repeated Column Index in Printed Boundary Matrix `M` (Eq. (37))

- **Source location**: Section 2.5 (`arXiv:2411.03090v1`), Eq. (37).
- **Note**: The displayed matrix $\mathbf{M}$ in Eq. (37) prints the $(i, j)$ off-diagonal entry as $-2 A w_j n_\alpha c_{j\alpha} c_{j\beta} c_{j\beta}$ (with $c_{j\beta}$ repeated twice) rather than $-2 A w_j n_\alpha c_{j\alpha} c_{j\beta} c_{i\beta}$ as required by the boundary residual definition Eq. (44). With the repeated $j$ index, the off-diagonal entries of column $j$ are independent of row $i$, and the closed-form solution Eq. (43) does not satisfy the resulting normal equations.
- **Formalization**:
  - Counterexample (`Papers/arxiv_2411_03090/BoundaryLeastSquares.lean`): `Papers.arxiv_2411_03090.erratum_matrixM_index_typo` shows that at `A = 1`, `paperLiteralBoundaryMatrixM 1 0 2 = 2 / 9` whereas `boundaryMatrixM 1 0 2 = 0`, and `alksBottomBoundarySol 1 fBar` fails the normal equations of the literal printed matrix at `f̃₂ = 1`.
  - Amended statement (`Papers/arxiv_2411_03090/BoundaryLeastSquares.lean`): `boundaryMatrixM` uses `⟪d2q9.vel j, d2q9.vel i⟫_ℝ`, matching `inletBoundaryResidual` identically (`inletBoundaryResidual_eq_system`) and making `alksBottomBoundarySol` the exact unique least-squares minimizer (`alksBottomBoundarySol_normal_eq`, `alksBottomBoundarySol_eq_pinv`).

### 5. Six-Row Prose Description vs. Nine-Row Least-Squares Solution (Section 2.5, Eq. (43))

- **Source location**: Section 2.5 (`arXiv:2411.03090v1`), prose preceding Eq. (37) and Eq. (43).
- **Note**: The prose in Section 2.5 describes determining $(\tilde{f}_4, \tilde{f}_7, \tilde{f}_8, \tilde{\mu}_x, \tilde{\mu}_y)$ so that the six coefficients of $\delta f_2, \delta f_4, \delta f_5, \delta f_6, \delta f_7, \delta f_8$ vanish (a $6 \times 5$ system). However, the closed-form formula Eq. (43) is the unique least-squares minimizer of the full 9-row system including rows $1$ and $3$ (the tangential directions $\delta f_1, \delta f_3$), which gives a strictly larger residual on the 6-row subsystem than the 6-row least-squares minimizer.
- **Formalization**:
  - Counterexample (`Papers/arxiv_2411_03090/BoundaryLeastSquares.lean`): `Papers.arxiv_2411_03090.erratum_six_row_vs_nine_row_least_squares` exhibits at `A = 0` and `f̃₅ = 1` the distinct 6-row least-squares minimizer `(1 / 3, 5 / 6, -1 / 6, 1 / 2, 1 / 3)` with squared 6-row residual `1 / 6 < 7 / 24`.
  - Amended statement (`Papers/arxiv_2411_03090/BoundaryLeastSquares.lean`): `isLeastSquaresSol_alksBottomBoundarySol` and `alksBottomBoundarySol_unique` characterize `alksBottomBoundarySol` as the unique Euclidean least-squares solution of the full 9-row system.

### 6. Arithmetic Value in Table 7, Row 1 (Section 3.4)

- **Source location**: Section 3.4 (`arXiv:2411.03090v1`), Table 7, Row 1.
- **Note**: Row 1 of Table 7 prints $141 \times 161 \times 12 \times 8 = 3.88\,\mathrm{MB}$. The product $141 \times 161 \times 12 \times 8$ equals $2{,}179{,}296\text{ bytes} \approx 2.18\,\mathrm{MB}$; the printed value $3.88\,\mathrm{MB}$ matches $201 \times 201 \times 12 \times 8 = 3{,}878{,}496\text{ bytes}$ from Row 1 of Table 5 (Section 3.3).
- **Formalization**:
  - Counterexample (`Papers/arxiv_2411_03090/Benchmarks.lean`): `Papers.arxiv_2411_03090.erratum_table_heatsink_alks_row1_arithmetic` verifies `141 * 161 * 12 * 8 = 2179296`, `201 * 201 * 12 * 8 = 3878496`, and `|(2179296 : ℝ) - 3880000| > 1700000`.
  - Amended statement (`Papers/arxiv_2411_03090/Benchmarks.lean`): `heatsink_memory_bytes` and `unsteadyThermalMemoryALKS` record the exact byte count `2,179,296` for Row 1 and total `27,248,101,104` bytes.

## Source & Attribution

- **Title**: *Adjoint lattice kinetic scheme for topology optimization in fluid problems*
- **Author(s)**: Yuta Tanabe, Kentaro Yaji, and Kuniharu Ushijima
- **Source**: <https://arxiv.org/abs/2411.03090> (`arXiv:2411.03090v1`, `main.tex`)
- **Copyright**: Copyright © 2024 Yuta Tanabe, Kentaro Yaji, and Kuniharu Ushijima (retained under the source license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (<https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided as-is, without warranties of any kind (see Section 5 of CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2411_03090.lean`, `Papers/arxiv_2411_03090/*.lean`), and `README.md` are an AI-generated adaptation translating and formalizing the mathematical statements and proofs of the preprint into Lean 4, with repaired statements and counterexamples for six minor printed discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**:
  - Topology optimization relaxation, disjoint domain splits, RAMP material interpolations, Boussinesq buoyancy, fictitious solid heat source, and differentiability-guarded incompressible thermal-fluid PDEs (§§2.1–2.2, 3.3–3.4).
  - LBM BGK collision, spatial-shift streaming reduction at `τ = 1`, Brinkman and thermal external force steps, macroscopic LKS update fixed points and affine/shear invariance, and discrete-velocity Boltzmann conservation balances (§§2.3–2.4, Appendix A).
  - Discrete macroscopic adjoint moments, ALKS adjoint equilibria, linearized LKS equilibrium variations, Fréchet integration-by-parts identities, continuous-adjoint space-time transport integration by parts, source variational pairings, terminal/initial time-flux vanishing, pointwise Lagrangian interior variation identity, sensitivity extraction, boundary penalty variations, six adjoint boundary residuals, normal-flux boundary pairings, and backward-marching ALKS steps and updates (§2.5, Appendix A).
  - Exact algebraic and Euclidean least-squares analysis of the overdetermined `9 × 5` D2Q9 inlet boundary adjoint system, geometric incoming-population criterion, full column rank for all `A : ℝ`, equivalence with the Moore–Penrose pseudoinverse, `A`-independence of boundary moments, and strict overdeterminedness (§2.5).
  - Second-order `O(ε²)` central finite-difference convergence and error bounds (§2.6), Reynolds and Rayleigh numbers, parabolic and time-periodic double-pipe inlet profiles, continuous objective/constraint functionals, concrete Poiseuille thermal-fluid optimization instantiation, and exact double-precision memory complexity theorems for Tables 1–8 (§§2.6, 3.1–3.4).
- **Outside scope**: Iterative 2D CFD simulation runs, Method of Moving Asymptotes (MMA) optimization iterations, and Heaviside-projection convergence plots reported numerically in Figs. 2–13 of the preprint are not executed as numerical solvers in Lean.

## Section-to-Module Map

| Source section | Lean module | Summary |
|:--- |:--- |:--- |
| Reusable LBM/LKS foundations | [`Stencil.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/FiniteVolume/LatticeBoltzmann/Stencil.lean), [`Equilibrium.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/FiniteVolume/LatticeBoltzmann/Equilibrium.lean) | Isotropic $DdQq$ stencils (`d1q3`, `d2q9`, `d3q19`, `d3q27`), LBM/LKS equilibria, Fréchet coordinate operators, and moment identities |
| §§2.1–2.2, §§3.3–3.4 | [`Papers/arxiv_2411_03090/Interpolation.lean`](Papers/arxiv_2411_03090/Interpolation.lean) | Density relaxation, RAMP interpolations, Boussinesq and solid heat sources, governing PDEs, Poiseuille solution |
| §§2.3–2.4, Appendix A | [`Papers/arxiv_2411_03090/LKS.lean`](Papers/arxiv_2411_03090/LKS.lean) | LBM collision-streaming, Brinkman/thermal force steps, LKS macroscopic updates, DVBEs, Formalization notes 1–3 |
| §2.5, Appendix A | [`Papers/arxiv_2411_03090/AdjointEquilibrium.lean`](Papers/arxiv_2411_03090/AdjointEquilibrium.lean) | Discrete adjoint moments, ALKS adjoint equilibria, linearized LKS variations, finite-sum pairings, Fréchet stress/thermal IBP |
| §2.5, Appendix A | [`Papers/arxiv_2411_03090/ALKS.lean`](Papers/arxiv_2411_03090/ALKS.lean) | Space-time transport IBP, source pairings, time-flux vanishing, interior Lagrangian variation identity, sensitivity extraction |
| §2.5, Appendix A | [`Papers/arxiv_2411_03090/ALKSDiscretization.lean`](Papers/arxiv_2411_03090/ALKSDiscretization.lean) | Boundary penalty variations, six adjoint BCs, normal-flux pairings, backward-marching ALKS steps and updates |
| §2.5 | [`Papers/arxiv_2411_03090/BoundaryLeastSquares.lean`](Papers/arxiv_2411_03090/BoundaryLeastSquares.lean) | `9 × 5` D2Q9 inlet boundary least-squares analysis, pseudoinverse uniqueness, Formalization notes 4–5 |
| §§2.6, 3.1–3.4 | [`Papers/arxiv_2411_03090/Benchmarks.lean`](Papers/arxiv_2411_03090/Benchmarks.lean) | Central-difference error bounds, Re/Ra, inlet profiles, functionals & constraints, Poiseuille optimality, Tables 1–8 memory bounds, Note 6 |
| Entry-point export | [`Papers/arxiv_2411_03090.lean`](Papers/arxiv_2411_03090/) | Re-exports all seven paper modules |
