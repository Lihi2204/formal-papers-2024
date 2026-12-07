# Radially symmetric solutions of the ultra-relativistic Euler equations in several space dimensions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, PDE reductions, contour-integration numerical
scheme theorems, self-similar ODE and 3-shock analysis, and multi-dimensional eigensystem from
Matthias Kunik, Adrian Kolb, Siegfried Müller, and Ferdinand Thein, *Radially symmetric solutions of
the ultra-relativistic Euler equations in several space dimensions* (`arXiv:2402.12857v1`).

## Formalization Notes

The notes below record four statement-level typographical discrepancies in the compiled source of
Matthias Kunik, Adrian Kolb, Siegfried Müller, and Ferdinand Thein, *Radially symmetric solutions of
the ultra-relativistic Euler equations in several space dimensions* (`arXiv:2402.12857v1`), verified
by compiling genuine-carrier counterexamples in
[`AppendixBDiscrepancies.lean`](Papers/arxiv_2402_12857/AppendixBDiscrepancies.lean) and formalized in amended form in
[`Eigensystem.lean`](Papers/arxiv_2402_12857/Eigensystem.lean) and [`UREEigensystem.lean`](Papers/arxiv_2402_12857/UREEigensystem.lean).

1. **Similarity diagonalization factor order (`appendix.tex`, line 674)**:
   - *Printed text*: States $\mathbf{R}_{\bar{\mathbf{n}}} \mathbf{A}_{\bar{\mathbf{n}}} \mathbf{L}_{\bar{\mathbf{n}}} = \mathbf{\Lambda}_{\bar{\mathbf{n}}}$ alongside $\mathbf{R}_{\bar{\mathbf{n}}} \mathbf{L}_{\bar{\mathbf{n}}} = \mathbf{I}$.
   - *Counterexample*: In [`rightEigMatrix_mul_ureFluxJacobian_mul_leftEigMatrix_ne`](Papers/arxiv_2402_12857/AppendixBDiscrepancies.lean#L116-L170), at $d = 2$, $p = 1$, $\bar{\mathbf{u}} = \mathbf{0}$, $\bar{\mathbf{n}} = \mathbf{e}_1$, and $\overline{\mathbf{T}}_{\bar{\mathbf{n}}} = \mathbf{I}_2$, $\mathbf{R}_{\bar{\mathbf{n}}} \mathbf{A}_{\bar{\mathbf{n}}} \mathbf{L}_{\bar{\mathbf{n}}} \neq \mathbf{\Lambda}_{\bar{\mathbf{n}}}$ whereas $\mathbf{L}_{\bar{\mathbf{n}}} \mathbf{A}_{\bar{\mathbf{n}}} \mathbf{R}_{\bar{\mathbf{n}}} = \mathbf{\Lambda}_{\bar{\mathbf{n}}}$.
   - *Repair*: Formalized as `leftEigMatrix_mul_fluxJacobianMatrix_mul_rightEigMatrix` ($\mathbf{L}_{\bar{\mathbf{n}}} \mathbf{A}_{\bar{\mathbf{n}}} \mathbf{R}_{\bar{\mathbf{n}}} = \mathbf{\Lambda}_{\bar{\mathbf{n}}}$) and `rightEigMatrix_mul_eigDiagMatrix_mul_leftEigMatrix` ($\mathbf{R}_{\bar{\mathbf{n}}} \mathbf{\Lambda}_{\bar{\mathbf{n}}} \mathbf{L}_{\bar{\mathbf{n}}} = \mathbf{A}_{\bar{\mathbf{n}}}$) in [`Eigensystem.lean`](Papers/arxiv_2402_12857/Eigensystem.lean).

2. **Conserved tangential momentum $\bar{w}_{\mathbf{t}_i}$ vs. velocity $u_{\mathbf{t}_i}$ (`appendix.tex`, lines 863 and 875)**:
   - *Printed text*: The left shear eigenvector equation (`eq:left-eigenvector-0`) and the definition of $S$ print $u_{\mathbf{t}_i}$ in place of the conserved tangential momentum component $\bar{w}_{\mathbf{t}_i} = \bar{\mathbf{t}}_i \cdot \bar{\mathbf{w}}$ (compare line 1024, which uses $4 p \bar{u}_{\mathbf{t}_i} \sqrt{1 + |\bar{\mathbf{u}}|^2} = \bar{w}_{\mathbf{t}_i}$).
   - *Counterexample*: In [`printedLeftEigMatrix_mul_rightEigMatrix_ne_one`](Papers/arxiv_2402_12857/AppendixBDiscrepancies.lean#L292-L378), at $d = 2$, $p = 1$, $\bar{\mathbf{u}} = (0, 1)$, $\bar{\mathbf{n}} = (1, 0)$, and $\overline{\mathbf{T}}_{\bar{\mathbf{n}}} = \mathbf{I}_2$, the literal printed left matrix satisfies $\mathbf{L}_{\bar{\mathbf{n}},\mathrm{printed}} \mathbf{R}_{\bar{\mathbf{n}}} \neq \mathbf{I}_3$.
   - *Repair*: Formalized with $\bar{w}_{\mathbf{t}_i}$ in `eigSumS` and `leftEigVecZero` in [`Eigensystem.lean`](Papers/arxiv_2402_12857/Eigensystem.lean), giving `leftEigMatrix_mul_rightEigMatrix` ($\mathbf{L}_{\bar{\mathbf{n}}} \mathbf{R}_{\bar{\mathbf{n}}} = \mathbf{I}$).

3. **Normal velocity factor in primitive acoustic eigenvalues (`appendix.tex`, line 962)**:
   - *Printed text*: Prints $\lambda_\pm = \frac{2 u_n^2}{3 + 2|\bar{\mathbf{u}}|^2} \pm \frac{\sqrt{2(|\bar{\mathbf{u}}|^2 - u_n^2) + 3}}{3 + 2|\bar{\mathbf{u}}|^2}$ with $2 u_n^2$ instead of $2 u_n \sqrt{1 + |\bar{\mathbf{u}}|^2}$.
   - *Counterexample*: In [`det_ureFluxJacobian_sub_printedUreEigenvaluePlus_ne_zero`](Papers/arxiv_2402_12857/AppendixBDiscrepancies.lean#L393-L433), at $d = 2$, $p = 1$, $\bar{\mathbf{u}} = \bar{\mathbf{n}} = (1, 0)$, $\det(\mathbf{A}_{\bar{\mathbf{n}}} - \lambda_{+,\mathrm{printed}} \mathbf{I}_3) \neq 0$.
   - *Repair*: Formalized with $2 u_n \sqrt{1 + |\bar{\mathbf{u}}|^2}$ in `ureEigenvalueMinus` and `ureEigenvaluePlus` in [`UREEigensystem.lean`](Papers/arxiv_2402_12857/UREEigensystem.lean), matching `eigenvalueMinus_primToConserved` and `eigenvaluePlus_primToConserved`.

4. **Denominator of primitive shear coefficient $\alpha_i$ (`appendix.tex`, line 1017)**:
   - *Printed text*: Prints $\alpha_i = -\frac{2 \bar{u}_{\mathbf{t}_i}\sqrt{1 + |\bar{\mathbf{u}}|^2}}{1 + |\bar{\mathbf{u}}|^2 + \sum_{i=2}^2 (\bar{u}_{\mathbf{t}_i})^2}$ instead of $-\frac{2 \bar{u}_{\mathbf{t}_i}\sqrt{1 + |\bar{\mathbf{u}}|^2}}{1 + 2\sum_{k=2}^d (\bar{u}_{\mathbf{t}_k})^2} = -\frac{2 \bar{u}_{\mathbf{t}_i}\sqrt{1 + |\bar{\mathbf{u}}|^2}}{1 + 2(|\bar{\mathbf{u}}|^2 - u_n^2)}$.
   - *Counterexamples*:
     - In $d = 3$ ([`ureFluxJacobian_mulVec_printedUreRightEigVecZero_ne`](Papers/arxiv_2402_12857/AppendixBDiscrepancies.lean#L470-L521)), at $p = 1$, $\bar{\mathbf{u}} = (0, 0, 1)$, $\bar{\mathbf{n}} = (1, 0, 0)$, $\overline{\mathbf{T}}_{\bar{\mathbf{n}}} = \mathbf{I}_3$, the truncated upper summation limit $i = 2..2$ yields $\mathbf{A}_{\bar{\mathbf{n}}} \mathbf{r}_{0,\mathrm{printed}}^3 \neq \lambda_0 \mathbf{r}_{0,\mathrm{printed}}^3$.
     - In $d = 2$ ([`ureFluxJacobian_mulVec_printedUreRightEigVecZero_ne_twoD`](Papers/arxiv_2402_12857/AppendixBDiscrepancies.lean#L526-L617)), at $p = 1$, $\bar{\mathbf{u}} = (1, 1)$, $\bar{\mathbf{n}} = (1, 0)$, $\overline{\mathbf{T}}_{\bar{\mathbf{n}}} = \mathbf{I}_2$ (where the upper limit $i = 2..2$ coincides with $i = 2..d$), the denominator discrepancy $1 + |\bar{\mathbf{u}}|^2 + \bar{u}_{\mathbf{t}_2}^2 = 1 + 2|\bar{\mathbf{u}}|^2 - u_n^2 = 4 \neq 3 = 1 + 2(|\bar{\mathbf{u}}|^2 - u_n^2)$ yields $\alpha_{2,\mathrm{printed}} \neq \alpha_2$ and $\mathbf{A}_{\bar{\mathbf{n}}} \mathbf{r}_{0,\mathrm{printed}}^2 \neq \lambda_0 \mathbf{r}_{0,\mathrm{printed}}^2$.
   - *Repair*: Formalized as `ureAlphaShear` in [`UREEigensystem.lean`](Papers/arxiv_2402_12857/UREEigensystem.lean), matching `alphaShear_primToConserved`.

## Source & Attribution

- **Title**: *Radially symmetric solutions of the ultra-relativistic Euler equations in several space dimensions*
- **Author(s)**: Matthias Kunik, Adrian Kolb, Siegfried Müller, Ferdinand Thein
- **Copyright**: Copyright © 2024 Matthias Kunik, Adrian Kolb, Siegfried Müller, Ferdinand Thein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.12857 (`arXiv:2402.12857v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized statements and proofs in [`Papers/arxiv-2402.12857.lean`](Papers/arxiv_2402_12857/) and
its submodules are proved unconditionally **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2402_12857` with zero extra
axioms and zero `sorry`s.

- **Covered mathematical content**: All compiled mathematical definitions, PDE reductions, integral
  and contour balance laws, numerical-scheme positivity and stationarity theorems (Section 3),
  self-similar ODE and 3-shock theorems (Section 4.2, Appendix A), benchmark initial-data setup
  (Benchmarks 1–5), and multi-dimensional flux-Jacobian and eigensystem derivations (Appendix B).
- **Non-theorem numerical computations**: MultiWave discretization parameters (`Table 1` in
  `num_res.tex`), floating-point Runge-Kutta decimal shock-state entries (`Table 2` /
  `tab:shock_dat_ex1`; the exact analytical formulas are formalized in
  [`SelfSimilarShock.lean`](Papers/arxiv_2402_12857/SelfSimilarShock.lean)), and multi-resolution PDE solver simulation
  plots (`Figs. 3–7`, i.e., `fig:example-1`–`fig:example-5` in `num_res.tex`) are numerical
  outputs rather than formal mathematical theorems and are not replicated numerically.
- **Appendix B discrepancies**: Four statement-level typographical discrepancies in Appendix B are
  documented in `## Formalization Notes`, refuted on genuine domain carriers in
  [`AppendixBDiscrepancies.lean`](Papers/arxiv_2402_12857/AppendixBDiscrepancies.lean), and formalized in amended form in
  [`Eigensystem.lean`](Papers/arxiv_2402_12857/Eigensystem.lean) and [`UREEigensystem.lean`](Papers/arxiv_2402_12857/UREEigensystem.lean).

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2402_12857/Defs.lean) | Minkowski metric, four-velocity, energy-momentum tensor, conservative Euler equations, state bijection `Θ` and its inverse, auxiliary flux `c(a,b)`, bounded velocity `v(u)`, Rankine-Hugoniot & entropy shock conditions, Benchmark 1–5 initial data |
| [`RadialReduction.lean`](Papers/arxiv_2402_12857/RadialReduction.lean) | Radial ansatz, origin continuity, quasi-1D PDE reduction (Eq. (4.1)), polar integral conservation laws, weak contour balance laws, stationary solutions |
| [`NumericalScheme.lean`](Papers/arxiv_2402_12857/NumericalScheme.lean) | Computational domain `𝒟`, CFL bounds (Lemma 3.1), quadratic discriminant lemma (Lemma 3.2), contour discretizations, `Euler` solver (Theorem 3.3, Definition 3.4), staggered scheme positivity preservation (Theorem 3.5), stationary reconstruction |
| [`SelfSimilarODE.lean`](Papers/arxiv_2402_12857/SelfSimilarODE.lean) | Self-similar ODE reduction (Eq. (4.3), Eq. (A.1)), denominator roots (Eq. (A.3)), maximal forward interval `√3 < ϑ_max < ∞`, strict monotonicity, and blowup limits (Eq. (A.4)) |
| [`SelfSimilarShock.lean`](Papers/arxiv_2402_12857/SelfSimilarShock.lean) | Shock curve `V_0` bijection on `[√3, 3] ≃ [-1, 0]`, comparison (Eq. (A.5)), unique shock ray `ϑ̃` (Eq. (4.4), Eq. (A.6)), explicit bounds (Eq. (A.7)), 3-shock equivalence (Eq. (4.5)), Example 1 piecewise shock solution, Benchmark 1–5 radial fields |
| [`FluxJacobian.lean`](Papers/arxiv_2402_12857/FluxJacobian.lean) | Multi-D conserved/primitive bijection, pressure gradient, directional flux & Fréchet Jacobian `A_{n̄}` (Eqs. (B.2)–(B.5)), adapted orthonormal frames, characteristic polynomial (Eq. (B.6)) |
| [`Eigensystem.lean`](Papers/arxiv_2402_12857/Eigensystem.lean) | General-EOS right & left eigenvectors (Eqs. (B.7)–(B.8) and left eigenvector system), biorthogonality `L_{n̄} R_{n̄} = I` and `R_{n̄} L_{n̄} = I`, similarity diagonalization `L_{n̄} A_{n̄} R_{n̄} = Λ_{n̄}` |
| [`UREEigensystem.lean`](Papers/arxiv_2402_12857/UREEigensystem.lean) | Ultra-relativistic primitive eigenvalues (Appendix B), strict subluminal hyperbolicity `-1 < λ_- < λ_0 < λ_+ < 1`, repaired `α_i`, unconditional `D < 0`, and unconditional diagonalization |
| [`AppendixBDiscrepancies.lean`](Papers/arxiv_2402_12857/AppendixBDiscrepancies.lean) | Five genuine-carrier counterexamples refuting the literal printed formulas for the four Appendix B typographical discrepancies (`appendix.tex` lines 674, 863/875, 962, 1017) |
