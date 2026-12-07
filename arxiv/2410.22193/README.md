# GoRINNs: Godunov-Riemann Informed Neural Networks for Learning Hyperbolic Conservation Laws

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dimitrios G. Patsatzis, Mario di Bernardo, Lucia Russo, and Constantinos Siettos, *GoRINNs: Godunov-Riemann Informed Neural Networks for Learning Hyperbolic Conservation Laws* (`arXiv:2410.22193v3`; *Journal of Computational Physics* **534** (2025), 114002; staged source `template2.tex`).

## Formalization Notes

Verified mathematical discrepancies in the compiled LaTeX source (`template2.tex`, `arXiv:2410.22193v3`, before `\end{document}`), together with compiling Lean 4 counterexamples on intended-domain objects and amended theorems under standard Lean axioms.

---

### 1. Summed vs. Cellwise Residual Norms in the GoRINNs Loss Functional

- **Source location**: `arXiv:2410.22193v3` (`template2.tex`), Section 3.2 (Eqs. (15), (16), (17), lines 242–253) and Section 4 (Eqs. (20), (22), (25), lines 409, 455, 486), contrasted with Section 3.2 implementation text (line 334) and Algorithm 2 (lines 370–378).
- **Note**: Equations (16) and (17) sum the signed per-cell discrepancies over $i = 1, \ldots, N$ prior to taking the Euclidean norm squared in Eq. (15). Under periodic boundary conditions, opposite-sign cell residuals cancel (and flux differences in Eq. (17) telescope away), so vanishing of the summed objective $\mathcal{L}_{RH} = 0$ does not enforce the cellwise Rankine–Hugoniot condition (Eq. (13)). By contrast, line 334 and Algorithm 2 assemble the unsummed $(D \times N \times n_t)$- and $(N \times n_t)$-dimensional residual vectors $\mathcal{F}_{FVG}(\mathbf{P})$ and $\mathcal{F}_{RH}(\mathbf{P})$.
- **Lean counterexample**: `Papers.arxiv_2410_22193.sumRH_zero_not_implies_rhResidualVec_zero` (`Papers/arxiv_2410_22193/GoRINNsTheory.lean`) on a genuine 1-neuron logistic-sigmoid network (`ShallowNetwork.Params.single 1 (WithLp.toLp 2 fun _ ↦ 1) 0`), $N = 2$ periodic cells $(Q_0, Q_1, Q_2) = (1, -1, 1)$, and arithmetic mean $\bar{Q}_i = 0$ proves `gorinnSumRHLoss = 0` and `gorinnSumLoss = 0` while `rhResidualVec ≠ 0` at both cells and `0 < gorinnVecLoss`.
- **Formalized statement**: `Papers.arxiv_2410_22193.gorinnVecLoss_eq_zero_iff` (`Papers/arxiv_2410_22193/GoRINNsTheory.lean`) establishes that the cellwise least-squares residual vector loss `gorinnVecLoss` vanishes if and only if every predicted state and every cellwise Rankine–Hugoniot condition (`SatisfiesUnknownRoeCond`) holds identically.

---

### 2. Transformed Flux Jacobian `(2, 2)` Entry in Payne–Whitham Roe Derivation

- **Source location**: `arXiv:2410.22193v3` (`template2.tex`), Appendix C.4 (transformed flux Jacobian equation, line 1174).
- **Note**: For $\mathbf{f}(\mathbf{z}) = \bigl[z^1 z^2,\; (z^2)^2 + \frac{V_0 - V((z^1)^{-2})}{2\tau}\bigr]^\top$, differentiating the second component with respect to $z^2$ yields $2 z^2$, whereas the displayed equation on line 1174 prints $2 z^1$ in the $(2, 2)$ entry of $\partial_{\mathbf{z}} \mathbf{f}(\mathbf{z})$ (the averaged matrix $\hat{\mathbf{C}}_{i-1/2}$ on line 1188 uses $2 \bar{Z}^2$ accurately).
- **Lean counterexample**: `Papers.arxiv_2410_22193.pw_param_jacobian_entry22_ne` (`Papers/arxiv_2410_22193/PayneWhitham.lean`) on the paper's city traffic parameters (`pwCityTau = 13/20`, `pwCityV0 = 15`, `pwCityGamma = 1/8`, `pwCityBeta = 3/2`) at `z = ![2, 1]` ($\rho = 4 > 0$, $q = 2$) proves the true $(2, 2)$ Jacobian entry is $2 \neq 4 = 2 z^1$.
- **Formalized statement**: `Papers.arxiv_2410_22193.jacobianMatrix_pwFlux_comp_quadParamInverse` (`Papers/arxiv_2410_22193/PayneWhitham.lean`).

---

### 3. Line-Integral Exponent and Difference Sign in Payne–Whitham Roe Derivation

- **Source location**: `arXiv:2410.22193v3` (`template2.tex`), Appendix C.4 (lines 1180–1181).
- **Note**: In integrating the $(2, 1)$ entry of $\partial_{\mathbf{z}} \mathbf{f}(\mathbf{z}(\xi))$, lines 1180–1181 write $V((z^1(\xi))^2)$ and $V((z^1_{l,r})^2)$ with exponent $+2$ instead of $(z^1(\xi))^{-2}$ and $(z^1_{l,r})^{-2}$ (matching $\rho^{-1} = (z^1)^{-2}$ in the transformed flux Jacobian and final Roe matrix $\hat{\mathbf{A}}_{i-1/2}$ of Appendix C.4), and line 1181 reverses the denominator difference $(z^1_l - z^1_r)$ relative to $(z^1_r - z^1_l)$.
- **Lean counterexample**: `Papers.arxiv_2410_22193.pw_param_integral_exponent_ne` (`Papers/arxiv_2410_22193/PayneWhitham.lean`) on the `pwCity` parameters between `zl = ![1, 0]` and `zr = ![2, 0]` proves that the exact integral of the $(2, 1)$ Jacobian entry is strictly positive whereas the printed exponent-$+2$ quotient is strictly negative.
- **Formalized statement**: `Papers.arxiv_2410_22193.integral_pwParam_flux_entry10` and `Papers.arxiv_2410_22193.roeParamMatrix_pwFlux_eq_pwRoeMatrix` (`Papers/arxiv_2410_22193/PayneWhitham.lean`).

---

### 4. Shallow Water Diagonalizability Condition at Zero Depth

- **Source location**: `arXiv:2410.22193v3` (`template2.tex`), Appendix C.3 (Proposition C.3, lines 983–985).
- **Note**: The proof of Proposition C.3 writes $\mathrm{Tr}(\hat{\mathbf{A}}_{i-1/2})^2 - 4\,\mathrm{Det}(\hat{\mathbf{A}}_{i-1/2}) = 4 g \bar{h} \ge 0$ for $g > 0$ and $\bar{h} \ge 0$ as guaranteeing Roe property (ii) (diagonalizability with real eigenvalues). At $\bar{h} = 0$, the discriminant vanishes and the matrix $\bigl[\begin{smallmatrix} 0 & 1 \\ -u^2 & 2u \end{smallmatrix}\bigr]$ has a repeated eigenvalue $u$ with non-zero superdiagonal entry $1$, so it is not diagonalizable.
- **Lean counterexample**: `Papers.arxiv_2410_22193.not_isRealDiagonalizable_swDryMatrix` (`Papers/arxiv_2410_22193/ShallowWater.lean`) proves that for every $u \in \mathbb{R}$ the $\bar{h} = 0$ matrix fails `IsRealDiagonalizable`.
- **Formalized statement**: `Papers.arxiv_2410_22193.isRoeHyperbolicOn_sw` and `Papers.arxiv_2410_22193.isRoeMatrixOn_sw` (`Papers/arxiv_2410_22193/ShallowWater.lean`) establish Roe property (ii) and full Roe matrix certification on the positive-depth domain `swDomain = {u | 0 < u 0}`.

## Source & Attribution

- **Title**: *GoRINNs: Godunov-Riemann Informed Neural Networks for Learning Hyperbolic Conservation Laws*
- **Author(s)**: Dimitrios G. Patsatzis, Mario di Bernardo, Lucia Russo, Constantinos Siettos
- **Copyright**: Copyright © 2024 Dimitrios G. Patsatzis, Mario di Bernardo, Lucia Russo, Constantinos Siettos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22193v3 (`arXiv:2410.22193v3`); DOI: https://doi.org/10.1016/j.jcp.2025.114002; Journal of Computational Physics, 534 (2025): 114002
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal theorems in `Papers.arxiv_2410_22193` are verified in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

- **Formalized in full**: conservation-law PDE systems and hyperbolicity (Section 2), high-resolution Godunov-type finite-volume schemes, fluctuations, flux limiters, ghost-cell periodic conservation, and operator splitting (Section 3.1, Section 3.3, Algorithm 1), GoRINNs Proposition 1, chain-rule Roe decomposition, cellwise vs. summed optimization losses, logistic-sigmoid shallow neural network calculus, parameter count $L(D + 2)$, output-bias invariance, and discrete error metrics (Section 3.2, Algorithm 2), general parameter-vector Roe linearization and the HLLE two-wave solver (Appendix B), and all four benchmark PDE systems—inviscid Burgers', Lighthill–Whitham–Richards (LWR), Shallow Water (SW), and Payne–Whitham (PW)—together with Propositions C.1–C.4, PW reverse-engineering impossibility, and density-only GoRINNs secant Roe certification (Section 4, Appendices A and C).
- **Outside formal scope**: empirical MATLAB simulations, numerical Levenberg–Marquardt optimization runs, runtime timings, Table 1 numerical error measurements, and plot figures (Section 3.3, Section 4 plots, and Appendix D).

## Module Overview

| Module | Source Sections | Summary of Formalized Content |
|:--- |:--- |:--- |
| [`HyperbolicSystems.lean`](Papers/arxiv_2410_22193/HyperbolicSystems.lean) | Sec. 2, Sec. 3.1, App. B.2 | Conservation-law systems `IsClassicalSystemSolution`, `partiallyKnownFlux`, Jacobian matrix, real-diagonalizable hyperbolicity `IsHyperbolicOn` (including $1 \times 1$ and $2 \times 2$ distinct-discriminant eigenbases), Roe matrix conditions `IsRoeMatrixOn`, and HLLE wave/conservation identities (`hlleMiddleState`, `hlle_fluctuation_sum`). |
| [`GodunovScheme.lean`](Papers/arxiv_2410_22193/GodunovScheme.lean) | Sec. 3.1, Sec. 3.3, Alg. 1 | Wave-speed splitting `speedNeg`/`speedPos`, fluctuations `fluctNeg`/`fluctPos` (`fluctNeg_add_fluctPos_of_eigen`), van Leer / minmod / superbee flux limiters, high-resolution step `godunovHRStep`, equivalence with `conservativeUpdate`, periodic/outflow ghost cells, periodic mass conservation, and source splitting `splitGodunovStep`. |
| [`SigmoidNetwork.lean`](Papers/arxiv_2410_22193/SigmoidNetwork.lean) | Sec. 3.2, Sec. 3.3, Table 1 | Logistic sigmoid activation (`logisticSigmoid`, `tanh` relation, $C^\infty$ regularity), shallow feedforward network `gorinnNet` (`ShallowNetwork.Params D L`), exact gradient, parameter count `L * (D + 2)`, output-bias invariance (`output_bias_invariance`), 5-neuron witness `witnessParams`, and `maxL1Error` / `meanL1Error` / `mseError` metrics. |
| [`RoeParameterVector.lean`](Papers/arxiv_2410_22193/RoeParameterVector.lean) | App. B, App. B.1, App. C.3–C.4 | Straight-line Jacobian average `lineAvgJacobian`, general Roe parameter-vector matrices `roeParamB`/`roeParamC`/`roeParamMatrix` (Rankine–Hugoniot and consistency theorems), and the 2D quadratic parameter map `quadStateParam`/`quadParamInverse`. |
| [`GoRINNsTheory.lean`](Papers/arxiv_2410_22193/GoRINNsTheory.lean) | Sec. 3.2, Alg. 2, Sec. 4.4 | Proposition 1 (`gorinnRoeMatrix_eq_decomp`, `gorinn_prop1_rankineHugoniot`, `gorinn_prop1_consistent`, `gorinn_isRoeMatrixOn`, `gorinn_prop1_conservative`), cellwise vs. summed loss analysis (`gorinnVecLoss_eq_zero_iff`, `sumRH_zero_not_implies_rhResidualVec_zero`), and the 1D-closure exact secant Roe solver (`secantClosureRoeMatrix`). |
| [`BurgersAndLWR.lean`](Papers/arxiv_2410_22193/BurgersAndLWR.lean) | Sec. 4.1–4.2, App. A.1–A.2, App. C.1–C.2 | Burgers' and LWR fluxes, Gaussian profiles, strict concavity of LWR flux, Propositions C.1–C.2 (`isRoeMatrixOn_burgers`, `isRoeMatrixOn_lwr`), Roe-average uniqueness off the diagonal, GoRINNs residual reductions, and periodic/CFL witnesses. |
| [`ShallowWater.lean`](Papers/arxiv_2410_22193/ShallowWater.lean) | Sec. 4.3, App. A.3, App. C.3 | Shallow Water equations on `swDomain`, quadratic parameter-vector derivation, Proposition C.3 (`isRoeMatrixOn_sw`), eigenvalues/eigenvectors and wave decomposition, dry-bed non-diagonalizability witness, GoRINNs pressure closure reductions, and 5-neuron / transonic witnesses. |
| [`PayneWhitham.lean`](Papers/arxiv_2410_22193/PayneWhitham.lean) | Sec. 4.4, App. A.4, App. C.4 | Payne–Whitham optimal-velocity model, repaired parameter-vector derivation and Proposition C.4 (`isRoeMatrixOn_pw`), city-scenario formalization notes witnesses, impossibility of arithmetic-mean Jacobian reverse-engineering (`exists_pw_arithAvg_jacobian_not_rh`), and density-only GoRINNs certification. |

## Verification

Build and inspect the full formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2410_22193
```

See `## Formalization Notes` for verified statement discrepancies between the compiled source and the Lean formalization.
