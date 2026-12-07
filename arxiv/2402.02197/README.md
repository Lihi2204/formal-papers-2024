# Numerical solution to a Parabolic-ODE Solow model with spatial diffusion and technology-induced motility (`arXiv:2402.02197`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical formula and proof-step discrepancies found in `arxivODE.tex` (`arXiv:2402.02197v1`), together with their repairs in `Papers/arxiv_2402_02197/` and compiling counterexamples in [`Examples.lean`](Papers/arxiv_2402_02197/Examples.lean).

1. **Missing square on `w_i` in the 1D normal matrix `Λ` (Section 2, `arxivODE.tex`, line 105)**
   - **Source statement**: Line 102 defines $B(\mathbf{d}) = \sum_{i=1}^s (U_0 - U_i + \mathbf{c}_i^T \mathbf{d})^2 w_i^2$, yielding the normal system $\sum_{i=1}^s w_i^2 \mathbf{c}_i \mathbf{c}_i^T \mathbf{d} = -\sum_{i=1}^s w_i^2 (U_0 - U_i)\mathbf{c}_i$ in line 104, but line 105 defines $\Lambda := \sum_{i=1}^s w_i \mathbf{c}_i \mathbf{c}_i^T$ (omitting the square on $w_i$) and then solves $\mathbf{d} = \sum_{i=1}^s (U_i - U_0) w_i^2 \Lambda^{-1} \mathbf{c}_i$ in line 106. (Line 101 also writes $U_i$ instead of $U_0$ inside $\mathbf{d}$.)
   - **Counterexample**: For the 2-node star $x_0 = 0$, $x_1 = -1$, $x_2 = 1$ with weights $w_1 = w_2 = 2$ and values $U_0 = 0$, $U_1 = U_2 = 1$, $\sum_{i=1}^2 w_i \mathbf{c}_i \mathbf{c}_i^T = \mathrm{diag}(4, 1) \neq \mathrm{diag}(8, 2) = \sum_{i=1}^2 w_i^2 \mathbf{c}_i \mathbf{c}_i^T$, so plugging $\Lambda^{-1} = \mathrm{diag}(1/4, 1)$ into line 106 gives $\mathbf{d} = (0, 4)^T$ instead of the true minimizer $(0, 2)^T$ (`erratum_1D_normal_matrix_unsquared` in [`Examples.lean`](Papers/arxiv_2402_02197/Examples.lean)).
   - **Formalization**: Define `normalMatrix1D` as $\Lambda = \sum_{i=1}^s w_i^2 \mathbf{c}_i \mathbf{c}_i^T$ in [`GFDMStencil1D.lean`](Papers/arxiv_2402_02197/GFDMStencil1D.lean), under which `isMin_weightedQuadError1D_gfdmDerivVec1D` holds.

2. **Weight index typo in entry `(5, 2)` of the 2D matrix `W` (Section 3, `arxivODE.tex`, line 188)**
   - **Source statement**: In the display of $\boldsymbol{W}$ (lines 182–190), column 2 of row 5 is written $h_2 k_2 w_s^2$ rather than $h_2 k_2 w_2^2$, inconsistent with $\boldsymbol{b} = \boldsymbol{W}(\boldsymbol{U} - u_0 \boldsymbol{1})$ in lines 170 and 180.
   - **Counterexample**: On a 3-node star with $(h_2, k_2) = (1, 1)$, $w_2 = 1$, and $w_3 = 2$, the $(5, 2)$ entry is $h_2 k_2 w_2^2 = 1 \neq 4 = h_2 k_2 w_3^2$ (`erratum_2D_weight_matrix_entry_5_2` in [`Examples.lean`](Papers/arxiv_2402_02197/Examples.lean)).
   - **Formalization**: Define `gfdmWeightMatrix2D` with uniform entries $c_{i,a} w_i^2$ in [`GFDMStencil2D.lean`](Papers/arxiv_2402_02197/GFDMStencil2D.lean).

3. **Omitted `(n + 1)` factor in the geometric-sum bound for `Ã^{n+1}` (Section 4, Proof of Theorem 4.1, `arxivODE.tex`, line 280)**
   - **Source statement**: Line 280 writes $\tilde{A}^{n+1} \leq \tau_i \sum_{k=0}^n \rho^k \leq \tau_i e^{T |g(A^n) + A^n g'(\eta)|}$.
   - **Counterexample**: When $g \equiv 0$ ($\rho = 1$, $T = 0$), $\tau_i = 1$, and $n = 1$, $\tau_i \sum_{k=0}^1 \rho^k = 2 > 1 = \tau_i e^{0}$ (`erratum_geom_sum_bound_missing_factor` in [`Examples.lean`](Papers/arxiv_2402_02197/Examples.lean)). Since $\tau_i = \Delta t R_A$ carries a factor of $\Delta t$ and $(n + 1)\Delta t \leq T + \Delta t$, the asymptotic order $\tilde{A}^{n+1} = \mathcal{O}(\Delta t + h^2)$ remains valid.
   - **Formalization**: Use the discrete Grönwall inequality (`discrete_gronwall_step_affine_exp`) to obtain $\tilde{A}^m \leq e^{T L_A}(\tilde{A}^0 + T R_A)$ in `error_A_global_le` ([`Convergence.lean`](Papers/arxiv_2402_02197/Convergence.lean)).

4. **Sign and overline slips in the motility-flux difference expansion and `Φ₁` (Section 4, Proof of Theorem 4.1, `arxivODE.tex`, lines 306, 318, and 324)**
   - **Source statement**: Line 306 writes $m_{01} \tilde{k}^n_0 \sum_{i=1}^s m_{i1} A^n_i$ (missing the overline on $\overline{A}^n_i$), line 318 drops the leading minus sign on the right-hand side of $-\chi[\sum m_{i1} k^n_i \sum m_{i1} A^n_i - \sum m_{i1} \overline{k}^n_i \sum m_{i1} \overline{A}^n_i]$, and line 324 carries those flipped signs and missing overlines into $\Phi_1$.
   - **Counterexample**: On the 8-node unit-spacing star centered at $(0, 0)$ with $\chi = 1$, $\delta = 1$, $f'(\xi) = 0$, $\overline{A}_0^n = 0$, and $\overline{A}_i^n = h_i^2$ ($\Delta_h \overline{A} = 2$), the literal expression `solowPhi1PaperLiteral` evaluates to $-1 \neq 3 = \mathrm{solowPhi1}$ (`erratum_phi1_paper_literal_ne_solowPhi1` in [`Examples.lean`](Papers/arxiv_2402_02197/Examples.lean)).
   - **Formalization**: Establish the exact bilinear identity `gfdmFlux2D_sub` ([`Scheme.lean`](Papers/arxiv_2402_02197/Scheme.lean)) and define `solowPhi1` with the exact signs and $\overline{A}_i^n$ terms in `error_k_one_step_eq` ([`Convergence.lean`](Papers/arxiv_2402_02197/Convergence.lean)).

5. **Sign and node-index slips in `Ψ` (Section 4, Proof of Theorem 4.1, `arxivODE.tex`, lines 325–326)**
   - **Source statement**: Inside the coefficient multiplying $\Delta t \tilde{A}^n$, line 325 writes $-\chi m_{00} k^n_0$ instead of $+\chi m_{00} k^n_0$ (from $-\chi k^n_0 (-m_{00} A^n_0 + \sum m_{i0} A^n_i)$), and line 326 writes $|\chi \sum_{i=1}^s m_{i1} k^n_0| \sum_{i=1}^s |m_{i1}| + |\chi \sum_{i=1}^s m_{i2} k^n_0| \sum_{i=1}^s |m_{i2}|$ with $k^n_0$ instead of $k^n_i$.
   - **Counterexample**: On the 8-node unit-spacing star centered at $(0, 0)$ with $\chi = 1$, $f \equiv 0$, $k_0 = 1$, and $k_i = \mathbf{1}_{i=0}$, the literal expression evaluates to $24/5 \neq 149/30 = \mathrm{solowPsi}$ (`erratum_psi_paper_literal_ne_solowPsi` in [`Examples.lean`](Papers/arxiv_2402_02197/Examples.lean)).
   - **Formalization**: Define `solowPsi` with $+\chi m_{00} k^n_0$ and $\sum_{i=1}^s m_{ia} k^n_i$ in [`Convergence.lean`](Papers/arxiv_2402_02197/Convergence.lean).

6. **Omitted `k̃^n` multiplier and coupling/truncation terms in the recurrence summary (Section 4, Proof of Theorem 4.1, `arxivODE.tex`, line 330)**
   - **Source statement**: Line 330 abbreviates line 324–326 as $\tilde{k}^{n+1} \leq \tilde{k}^n |1 - \Delta t(m_{00} + \Phi_1)| + \Delta t \Phi_2$, omitting the factor $\tilde{k}^n$ multiplying $\Delta t \Phi_2$ (which is restored in line 334, $|1 - \Delta t(m_{00} + \Phi_1)| + \Delta t \Phi_2 < 1$) as well as $+\Delta t \tilde{A}^n \Psi + \mathcal{O}(\Delta t(\Delta t, h_i^2, k_i^2))$.
   - **Counterexample**: For $\tilde{k}^n = 10$, $\Delta t = 1/10$, $m_{00} = 1$, $\Phi_1 = 0$, and $\Phi_2 = 1$, $10 \cdot |1 - 0.1| + 0.1 \cdot 1 = 9.1 < 10.0 = 10 \cdot (|1 - 0.1| + 0.1 \cdot 1)$ (`erratum_line330_missing_factor_and_coupling` in [`Examples.lean`](Papers/arxiv_2402_02197/Examples.lean)).
   - **Formalization**: Prove the full coupled contraction inequality `error_k_one_step_le` and global convergence bounds `solow_gfdm_convergence` / `solow_gfdm_convergence_margin` in [`Convergence.lean`](Papers/arxiv_2402_02197/Convergence.lean).

## Source & Attribution

- **Title**: *Numerical solution to a Parabolic-ODE Solow model with spatial diffusion and technology-induced motility*
- **Author(s)**: Nicolás Ureña, Antonio M. Vargas
- **Copyright**: Copyright © 2024 Nicolás Ureña, Antonio M. Vargas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.02197 (`arXiv:2402.02197v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of the mathematical model, 1D and 2D Generalized Finite Difference Method (GFDM) weighted least-squares derivative discretizations, explicit time-marching schemes, local truncation error estimates, and conditional convergence theory (Theorem 4.1 and Remarks 4.1–4.2) from `arxivODE.tex` (`arXiv:2402.02197v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations are scoped inside `namespace Papers.arxiv_2402_02197` and re-exported by [`Papers/arxiv_2402_02197.lean`](Papers/arxiv_2402_02197/).

## Module Map

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`Model.lean`](Papers/arxiv_2402_02197/Model.lean) | Section 1 (Eq. (1)) & Section 5 profiles | Capasso-type production function `solowProduction` / `solowProductionNat`, `cobbDouglasProduction`, 2D spatial differential operators (`partialX`, `partialY`, `laplacian2D`, `grad2D`, `div2D`), product rule `div2D_smul_grad2D_eq`, classical solution predicates `IsSolowClassicalSolution1D` and `IsSolowClassicalSolution2D`, and Section 5 initial/growth profiles `k0Example1D`, `gExample1D`, `gExample2D`. |
| [`GFDMStencil1D.lean`](Papers/arxiv_2402_02197/GFDMStencil1D.lean) | Section 2 (Eq. (3)) & Remark 4.1 | 1D GFDM star `Star1D`, weighted quadratic residual `weightedQuadError1D`, positive-definite normal matrix `normalMatrix1D`, normal-equation and `Matrix.IsLeastSquaresSol` equivalence, explicit weights `gfdmWeights1D` / `gfdmCenterWeight1D`, quadratic polynomial exactness (`gfdmDx1D_quadratic`, `gfdmDxx1D_quadratic`), and `C³` Taylor consistency (`abs_gfdmDx1D_sub_deriv_le`, `abs_gfdmDxx1D_sub_deriv_deriv_le`). |
| [`GFDMStencil2D.lean`](Papers/arxiv_2402_02197/GFDMStencil2D.lean) | Section 3 (Eqs. (4)–(7)) & Remark 4.1 | 2D GFDM star `Star2D`, `5 × 5` normal matrix `normalMatrix2D`, square-root factorization `A⁻¹ = Q Qᵀ` (`exists_inv_normalMatrix2D_eq_mul_transpose`), conservation `m₀₀ = ∑ m_{i0}` (`gfdmLapCenterWeight2D_eq_sum`), quadratic exactness (`gfdmDx2D_quadratic`, `gfdmDy2D_quadratic`, `gfdmLap2D_quadratic`), and `C³` consistency (`abs_gfdmDx2D_sub_partialX_le`, `abs_gfdmDy2D_sub_partialY_le`, `abs_gfdmLap2D_sub_laplacian2D_le`). |
| [`Scheme.lean`](Papers/arxiv_2402_02197/Scheme.lean) | Section 4 (Eqs. (8)–(10)) | Point clouds `Cloud1D` / `Cloud2D`, discrete motility fluxes `gfdmFlux1D` / `gfdmFlux2D`, bilinear flux difference identity `gfdmFlux2D_sub`, explicit schemes `IsGFDMScheme1D` / `IsGFDMScheme2D`, recursive orbit `gfdmOrbit2D`, forward-Euler bound `abs_forwardDiff_sub_deriv_le`, and 2D local truncation error `solow_2D_local_truncation_bound`. |
| [`Convergence.lean`](Papers/arxiv_2402_02197/Convergence.lean) | Section 4 (Theorem 4.1, Eqs. (11)–(12)) & Remark 4.2 | Discrete `ℓ^∞` grid norm `maxGridAbs`, corrected stability/coupling coefficients `solowPhi1`, `solowPhi2`, `solowPsi`, admissibility equivalence `abs_one_sub_add_lt_one_iff`, minimum star time-step `exists_min_dt_admissible_2D`, discrete Grönwall ODE error bound `error_A_global_le`, coupled PDE convergence bounds `solow_gfdm_convergence` / `solow_gfdm_convergence_margin`, and asymptotic convergence `solow_gfdm_tendsto`. |
| [`ClassicalConvergence.lean`](Papers/arxiv_2402_02197/ClassicalConvergence.lean) | Section 1 & Section 4 (Theorem 4.1) | End-to-end convergence theorem `solow_gfdm_convergence_of_classical` combining `IsSolowClassicalSolution2D`, `C²`-in-time / `C³`-in-space truncation bounds, and `solow_gfdm_convergence_margin`. |
| [`Examples.lean`](Papers/arxiv_2402_02197/Examples.lean) | Section 5.1–5.2 & Formalization Notes | Non-degenerate 2-node 1D star (`symmetricStar1D`) and 8-node 2D star (`eightNodeStar2D`) witnesses, joint satisfiability witness `joint_theorem31_witness` on a 9-node interior cloud in `(0, 1)²`, and compiling counterexamples for `## Formalization Notes`. |

## Scope & Notes

- **Scope**: Formalizes all mathematical definitions, discretizations, consistency bounds (Remark 4.1), conditional convergence theorem (Theorem 4.1), and star-wise minimum time-step criterion (Remark 4.2) in `arxivODE.tex` (`arXiv:2402.02197v1`). Section 5.1–5.2 ("Numerical examples", lines 347–580) reports qualitative descriptions of numerical simulations whose PNG plots are not bundled in the source archive; its analytical initial profiles (`k0Example1D`, `gExample1D`, `gExample2D`) and star sizes (`s = 2` in 1D, `s = 8` in 2D) are formalized in `Model.lean` and `Examples.lean`.
- **Axioms**: Every theorem in `Papers.arxiv_2402_02197` depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalization notes**: Formula and proof-step discrepancies identified in `arxivODE.tex` (`arXiv:2402.02197v1`) are documented in `## Formalization Notes` with compiling counterexamples in [`Examples.lean`](Papers/arxiv_2402_02197/Examples.lean).
