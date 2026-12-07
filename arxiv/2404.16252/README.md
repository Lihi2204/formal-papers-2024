# Stabilization of Hyperbolic Reaction-Diffusion Systems on Directed Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Riccardo Muolo, Anthony Hastir, and Hiroya Nakao, *"Stabilization of hyperbolic reaction-diffusion systems on directed networks through the generalized Routh-Hurwitz criterion for complex polynomials"* (`arXiv:2404.16252v1`, DOI `10.23919/SICEISCS60954.2024.10505754`).

## Formalization Notes

All section, equation, table, figure, and line references below refer to `SICE_ISCS.tex` (`arXiv:2404.16252v1`). Each discrepancy below has a compiling counterexample on genuine mode polynomials, Hurwitz-stable Brusselator equilibria, and complex eigenvalues of `networkLaplacian directedCycle4Matrix` in `source_errata_counterexamples` ([GeneralizedRouthHurwitz.lean](Papers/arxiv_2404_16252/GeneralizedRouthHurwitz.lean)).

### 1. Coefficients $a_3$, $a_4$, and $b_4$ of Equation (5) (Section 2, lines 127–145)

- **Source statement**: Expanding Equation (4) (lines 108–122) into the monic quartic Equation (5) ($\lambda^4 + \sum_{j=1}^4 (a_j + i b_j)\lambda^{4-j} = 0$), lines 139–143 print:
  - $a_3 = \varepsilon\bigl(-g_v + f_u + (D_u + D_v)\Lambda_{\mathrm{Re}}^\alpha\bigr)$,
  - $a_4 = \varepsilon\bigl[(f_u D_v + g_v D_u)\Lambda_{\mathrm{Re}}^\alpha + f_u g_v - f_v g_u + D_u D_v\bigl((\Lambda_{\mathrm{Re}}^\alpha)^2 + (\Lambda_{\mathrm{Im}}^\alpha)^2\bigr)\bigr]$,
  - $b_4 = \varepsilon\bigl((g_v D_u + f_u D_v)\Lambda_{\mathrm{Im}}^\alpha + D_u D_v \Lambda_{\mathrm{Re}}^\alpha \Lambda_{\mathrm{Im}}^\alpha\bigr)$,
  where $\varepsilon = (\tau_u \tau_v)^{-1}$.
- **Note**: Multiplying $(\tau_u \lambda^2 + \lambda - f_u - D_u \Lambda^\alpha)(\tau_v \lambda^2 + \lambda - g_v - D_v \Lambda^\alpha) - f_v g_u$ by $\varepsilon$ with $\Lambda^\alpha = \Lambda_{\mathrm{Re}}^\alpha + i \Lambda_{\mathrm{Im}}^\alpha$ yields:
  - $a_3 = \varepsilon\bigl(-g_v - f_u - (D_u + D_v)\Lambda_{\mathrm{Re}}^\alpha\bigr)$ (both signs after $-g_v$ are negated; note that the Section 3 proof on line 190 uses the corrected $-a_1 a_3$),
  - $a_4 = \varepsilon\bigl[(f_u D_v + g_v D_u)\Lambda_{\mathrm{Re}}^\alpha + f_u g_v - f_v g_u + D_u D_v\bigl((\Lambda_{\mathrm{Re}}^\alpha)^2 - (\Lambda_{\mathrm{Im}}^\alpha)^2\bigr)\bigr]$ (the squared imaginary part enters with a minus sign from $i^2 = -1$),
  - $b_4 = \varepsilon\bigl((g_v D_u + f_u D_v)\Lambda_{\mathrm{Im}}^\alpha + 2 D_u D_v \Lambda_{\mathrm{Re}}^\alpha \Lambda_{\mathrm{Im}}^\alpha\bigr)$ (the cross term carries a factor $2$).
- **Amended formalization & Lean counterexamples**: `coeffA3`, `coeffA4`, `coeffB4`, and `det_modeDetMatrix_eq` in [NetworkReactionDiffusion.lean](Papers/arxiv_2404_16252/NetworkReactionDiffusion.lean); conjuncts 1–3 of `source_errata_counterexamples` (`sourceCoeffA3`, `sourceCoeffA4`, `sourceCoeffB4`) in [GeneralizedRouthHurwitz.lean](Papers/arxiv_2404_16252/GeneralizedRouthHurwitz.lean) exhibit concrete Hurwitz-stable Brusselator configurations at $\Lambda = -1 + i$ whose corrected `modeMainPoly` is complex Hurwitz stable whereas replacing any of `coeffA3`, `coeffA4`, or `coeffB4` by its source variant produces a non-Hurwitz quartic.

### 2. Imaginary-Part Term in Equation (6) of Proposition 1 (Section 3, lines 176–177 and 193)

- **Source statement**: Lines 176–177 and line 193 write
  $$\upsilon := \varepsilon(\tau_u + \tau_v)\bigl[\tau_u + \tau_v - g_v \tau_u^2 - f_u \tau_v^2 - \tau_u^2 D_v \Lambda_{\mathrm{Re}}^\alpha - \tau_v^2 D_u \Lambda_{\mathrm{Re}}^\alpha\bigr] - \Lambda_{\mathrm{Im}}^\alpha (D_u + D_v)^2 > 0.$$
- **Note**: In $a_2^{(2)} = a_1(a_1 a_2 - a_3) - b_2^2$, substituting $b_2 = -\varepsilon \Lambda_{\mathrm{Im}}^\alpha (\tau_u D_v + \tau_v D_u)$ gives $b_2^2 = \varepsilon^2 (\Lambda_{\mathrm{Im}}^\alpha)^2 (\tau_u D_v + \tau_v D_u)^2$, so $a_2^{(2)} = \varepsilon^2 \upsilon$ holds with the imaginary-part damping term $-(\Lambda_{\mathrm{Im}}^\alpha)^2 (\tau_u D_v + \tau_v D_u)^2$ rather than $-\Lambda_{\mathrm{Im}}^\alpha (D_u + D_v)^2$ (which omits the square on $\Lambda_{\mathrm{Im}}^\alpha$ and uses $D_u + D_v$ in place of $\tau_u D_v + \tau_v D_u$). Note also that $b_2$ and $\Lambda_{\mathrm{Im}}^\alpha$ appear quadratically in $a_2^{(2)}$, making the true condition symmetric under $\Lambda_{\mathrm{Im}}^\alpha \mapsto -\Lambda_{\mathrm{Im}}^\alpha$, unlike the printed linear term $-\Lambda_{\mathrm{Im}}^\alpha(D_u+D_v)^2$.
- **Amended formalization & Lean counterexample**: `modeUpsilon`, `modeAlpha_eq_rhA22`, and `isComplexHurwitz_modeMainPoly_iff`; conjunct 4 of `source_errata_counterexamples` (`sourceUpsilon`) exhibits a Hurwitz-stable Brusselator mode at $\Lambda = -1 - i$ satisfying `sourceUpsilon > 0` while `modeUpsilon < 0` and `¬ modeMainPoly.IsComplexHurwitz`.

### 3. Missing $\eta$ Factors and Index in Equation (8) of Proposition 1 (Section 3, lines 179–180)

- **Source statement**: Lines 179–180 write
  $$\bigl(\gamma\beta - \alpha\bigr)\bigl[\alpha^2 b_4 - (a_1^2 b_4 - b_2 b_4)(\alpha b_2 - a_1\beta)\bigr] + (a_1^2 a_4 - b_2 b_4)\gamma^2 > 0.$$
- **Note**: From Table 1 with $b_1 = 0$, $\alpha = a_2^{(2)}$, $\beta = b_3^{(2)}$, $\gamma = a_3^{(3)}$, and $\eta = b_4^{(3)} = \alpha^2 b_4 - (a_1^2 a_4 - b_2 b_4)(\alpha b_2 - a_1 \beta)$, the fourth pivot is
  $$a_4^{(4)} = (\gamma \beta - \alpha \eta)\eta + (a_1^2 a_4 - b_2 b_4)\gamma^2.$$
  Relative to this identity, lines 179–180 write $(\gamma \beta - \alpha)$ instead of $(\gamma \beta - \alpha \eta)$, omit the outer factor $\eta$ multiplying the bracket, and print $a_1^2 b_4$ instead of $a_1^2 a_4$ inside the $\eta$ bracket.
- **Amended formalization & Lean counterexample**: `modeEta`, `modeDelta`, `modeEta_eq_rhB43`, `modeDelta_eq_rhA44`, and `isComplexHurwitz_modeMainPoly_iff`; conjunct 5 of `source_errata_counterexamples` (`sourceCondiThree`) exhibits a Hurwitz-stable Brusselator mode at $\Lambda = -1 + i$ satisfying `modeUpsilon > 0`, `modeGamma > 0`, and `sourceCondiThree > 0`, while `modeDelta < 0` and `¬ modeMainPoly.IsComplexHurwitz`.

### 4. Brusselator Activator Sign in Equations (9) and (10) (Section 4, lines 214 and 229)

- **Source statement**: Lines 214 and 229 write $f(u, v) = 1 - (b - 1)u + c u^2 v$ alongside $g(u, v) = b u - c u^2 v$, followed by the fixed point $(u^*, v^*) = (1, b/c)$ (line 220) and Jacobian $J_0 = \begin{bmatrix} b - 1 & c \\ -b & -c \end{bmatrix}$ (line 223).
- **Note**: Under $f(u, v) = 1 - (b - 1)u + c u^2 v$, evaluating at $(1, b/c)$ yields $1 - (b - 1) + b = 2 \neq 0$ and $\partial_u f(1, b/c) = b + 1$. Both $(1, b/c)$ and $J_0$ correspond instead to the standard Brusselator kinetics $f(u, v) = 1 - (b + 1)u + c u^2 v$.
- **Amended formalization & Lean counterexample**: `brusselatorF`, `brusselator_eq_zero_iff`, `hasFDerivAt_brusselatorF`; conjunct 6 of `source_errata_counterexamples` (`sourceBrusselatorF`) proves for all $b, c > 0$ that `(brusselatorF b c 1 (b / c), brusselatorG b c 1 (b / c)) = (0, 0)` whereas `sourceBrusselatorF b c 1 (b / c) = 2 ≠ 0`.

## Source & Attribution

- **Title**: *Stabilization of hyperbolic reaction-diffusion systems on directed networks through the generalized Routh-Hurwitz criterion for complex polynomials*
- **Author(s)**: Riccardo Muolo, Anthony Hastir, Hiroya Nakao
- **Copyright**: Copyright © 2024 Riccardo Muolo, Anthony Hastir, Hiroya Nakao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.16252 (`arXiv:2404.16252v1`); DOI: https://doi.org/10.23919/SICEISCS60954.2024.10505754; arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2404.16252v1` (submitted `2024-04-24`; source file `SICE_ISCS.tex`).
- **Formalized coverage**:
  - **Section 2**: Directed and symmetric network Laplacians (`networkLaplacian`, `digraphInLaplacian`), zero-eigenvalue and Gershgorin spectral-abscissa bounds (`re_le_zero_of_aeval_charpoly_networkLaplacian`, `re_lt_zero_of_ne_zero_of_aeval_charpoly_networkLaplacian`, `im_eq_zero_of_isSymm_networkLaplacian` and their `digraphInLaplacian` specializations), two-species second-order hyperbolic reaction-diffusion equations (`IsHyperbolicRDSol`) and their equivalence with first-order trajectories (`hyperbolicRDVectorField`, `isHyperbolicRDSol_iff_vectorField`), homogeneous steady states and the isolated $2 \times 2$ Jacobian (`homogEq`, `isolatedJacobian_isHurwitzStable_iff`), Fréchet differentiability (`hasFDerivAt_hyperbolicRDVectorField`), exact mode dispersion polynomial (`det_modeDetMatrix_eq`, `modeMainPoly_eq_C_mul_modeDetPoly`), exact $4|V| \times 4|V|$ spectral mode reduction (`hyperbolicRDLinearization_eigenvalue_iff`, `isHurwitzStable_hyperbolicRDLinearization_iff`), and nonlinear Poincaré–Lyapunov local exponential decay (`exists_ball_localExpDecay_hyperbolicRD`).
  - **Section 3**: Full quartic complex Routh–Hurwitz theory (proved via Bilharz–Frank reduction in `PaperLib.Analysis.ODE.ComplexQuarticHurwitz`), identification of the reaction-diffusion mode table entries (`modeUpsilon`, `modeAlpha`, `modeBeta`, `modeGamma`, `modeEta`, `modeDelta`) with `rhA11`–`rhA44`, the mode stability equivalence (`isComplexHurwitz_modeMainPoly_iff`), the end-to-end linear Hurwitz criterion (`isHurwitzStable_hyperbolicRDLinearization_routhHurwitz_iff`), and the nonlinear local exponential decay criterion (`exists_ball_localExpDecay_hyperbolicRD_routhHurwitz`).
  - **Section 4**: Brusselator kinetics, unique homogeneous equilibrium `(1, b / c)`, Fréchet derivatives, and isolated Hurwitz threshold `b < c + 1` (`brusselator_eq_zero_iff`, `brusselatorIsolatedJacobian_isHurwitzStable_iff`), together with exact directed vs. symmetrized 4-cycle and blowup stabilization/destabilization theorems (`directedCycle4_brusselator_stabilization_and_destabilization_witness`, `brusselatorFig1_symmetric_isHurwitzStable`, `brusselatorFig1_directedCycle4Blowup3_not_isHurwitzStable`).
  - **Figure/simulation boundary**: The 50-node Newman–Watts numerical simulation plots (Figure 2) and 3D parameter-surface visualizations (Figure 3) are not reproduced as floating-point plots; instead, exact algebraic theorems cover the Figure 2 parameter set `(1.3, 14, 0.5, 0.5, 2, 1)` on arbitrary symmetric networks vs. a concrete directed blowup network alongside the directed 4-cycle benchmark.
  - **Formula discrepancies**: Several algebraic sign/factor discrepancies in Equations (5), (6), (8), and (9)–(10) are corrected in the formalized definitions and isolated via compiling counterexamples in `## Formalization Notes` and `source_errata_counterexamples`.

## Module Map

| Source section / topic | Lean module | Key declarations |
|:--- |:--- |:--- |
| Quartic complex Routh–Hurwitz criterion (`b₁` general and `b₁ = 0`) | `PaperLib.Analysis.ODE.ComplexQuarticHurwitz` | `Polynomial.complexQuartic`, `Polynomial.rhA11`–`Polynomial.rhA44`, `Polynomial.isComplexHurwitz_complexQuartic_iff`, `Polynomial.forall_re_neg_of_complexQuartic_b1_zero_iff` |
| Section 2: Laplacians, hyperbolic RD system, spectral mode reduction, local decay | [NetworkReactionDiffusion.lean](Papers/arxiv_2404_16252/NetworkReactionDiffusion.lean) | `networkLaplacian`, `digraphInLaplacian`, `IsHyperbolicRDSol`, `hyperbolicRDLinearization`, `modeMainPoly`, `det_modeDetMatrix_eq`, `isHurwitzStable_hyperbolicRDLinearization_iff`, `exists_ball_localExpDecay_hyperbolicRD` |
| Sections 3–4: Generalized Routh–Hurwitz mode criterion, Brusselator witnesses, formalization notes disproofs | [GeneralizedRouthHurwitz.lean](Papers/arxiv_2404_16252/GeneralizedRouthHurwitz.lean) | `modeUpsilon`–`modeDelta`, `isComplexHurwitz_modeMainPoly_iff`, `isHurwitzStable_hyperbolicRDLinearization_routhHurwitz_iff`, `exists_ball_localExpDecay_hyperbolicRD_routhHurwitz`, `brusselatorIsolatedJacobian_isHurwitzStable_iff`, `directedCycle4_brusselator_stabilization_and_destabilization_witness`, `brusselatorFig1_symmetric_isHurwitzStable`, `brusselatorFig1_directedCycle4Blowup3_not_isHurwitzStable`, `source_errata_counterexamples` |
| Paper umbrella export | [../arxiv_2404_16252.lean](Papers/arxiv_2404_16252/) | Re-exports `NetworkReactionDiffusion` and `GeneralizedRouthHurwitz` |
