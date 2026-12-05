# Very weak solutions of the Dirichlet problem for 2-Hessian equation

## Formalization Notes

The notes below record two mathematical discrepancies observed during the Lean 4 formalization of Tongtong Li and Guohuan Qiu, *"Very weak solutions of the Dirichlet problem for 2-Hessian equation"* (`arXiv:2403.09356v1`, `main.tex`), together with compiling counterexamples and repaired Lean statements.

---

### 1. Boundary Regularity Hypothesis in Theorem 1.3

- **Source location**: `main.tex` (`arXiv:2403.09356v1`), Section 1, Theorem 1.3 (lines 160–166), in contrast with Section 4 (line 880).
- **Note**: In Section 1, Theorem 1.3 states that on a bounded `C^{2,\kappa}` domain `\Omega \subset \mathbb{R}^n` (`\kappa \in (0, 1)`) with `f \in C^{0,\kappa}(\overline{\Omega})`, `f > 0`, and any Dirichlet boundary datum `g \in C^{0,\kappa}(\partial\Omega)`, there exist infinitely many very weak solutions `v \in C^{1,\alpha}(\overline{\Omega})` to `\sigma_2(\nabla^2 v) = f` in `\Omega`, `v = g` on `\partial\Omega`, for any `\alpha < 1/(1 + n + n^2)` (including `\alpha \ge 0`). However, a `C^{1,\alpha}(\overline{\Omega})` solution is continuously differentiable up to the boundary (`C^1(\overline{\Omega})`), so its boundary trace `v|_{\partial\Omega} = g` must inherit `C^1` regularity along `\partial\Omega`. A general `C^{0,\kappa}(\partial\Omega)` boundary datum can fail to admit even a `C^1(\overline{\Omega})` extension. Indeed, Section 4 of the same source (line 880) assumes `g \in C^{2,\kappa}(\partial\Omega)` when constructing the `C^{2,\kappa}(\overline{\Omega})` harmonic extension `v^b`.
- **Lean counterexample (`Papers/arxiv-2403.09356/BoundaryObstruction.lean`)**:
  - `Papers.arxiv_2403_09356.holderOnWith_abs_coord`: for `n \ge 2` and `\kappa \le 1`, the coordinate absolute value `g(x) = |x_0|` is Lipschitz and hence `C^{0,\kappa}` on `\overline{B_1(0)}` and `\partial B_1(0)`.
  - `Papers.arxiv_2403_09356.no_c1_extension_abs_first_coord_on_unitBall`: no function `v \in C^1(\overline{B_1(0)})` agrees with `g(x) = |x_0|` on `\partial B_1(0)`.
  - `Papers.arxiv_2403_09356.not_exists_c1alpha_veryWeakDirichletSolution_abs_coord` and `Papers.arxiv_2403_09356.counterexample_mainthm_holder_boundary`: on the bounded `C^{2,\kappa}` domain `\Omega = B_1(0)` with `f \equiv 1 > 0` and `g(x) = |x_0| \in C^{0,\kappa}(\partial\Omega)`, no `C^{1,\alpha}(\overline{\Omega})` very weak Dirichlet solution exists for any `\alpha \ge 0`.
- **Amended statement (`Papers/arxiv-2403.09356/MainTheorems.lean`)**:
  - `Papers.arxiv_2403_09356.mainthm` replaces `g \in C^{0,\kappa}(\partial\Omega)` with `IsC2AlphaOn Ω κ g` (`g \in C^{2,\kappa}(\overline{\Omega})`), matching the `C^{2,\kappa}` boundary regularity used in Section 4 (`main.tex`, line 880), and proves the existence of infinitely many `C^{1,\alpha}(\overline{\Omega})` very weak Dirichlet solutions for every `0 \le \alpha < 1/(1 + n + n^2)`.

---

### 2. Outer Cut-off Region Argument in the Proof of Proposition 4.2

- **Source location**: `main.tex` (`arXiv:2403.09356v1`), Section 4, Step 3, proof of Proposition 4.2 (lines 1330–1332), in contrast with equation (4.18) (line 1054).
- **Note**: In lines 1330–1332, the proof writes *"Since `V_q = 0` in `\Omega - \tilde{\Omega}_{q+1}` and `\eta = 1` in the `l`-neighbourhood of `\tilde{\Omega}_{q+1}`, there holds `\eta^2(1 - \eta^2)\nabla(\tilde{v} - V_q) \otimes \nabla(\tilde{v} - V_q) = 0`."* Under condition (4.18) (line 1054), however, `(V_q, W_q, D_q) = (v^b, w^b, 0)` on `\Omega \setminus \tilde{\Omega}_{q+1}`, where the boundary potential `v^b` does not vanish in general (for instance, `v^b(x) = C(x_0^2 - x_1^2)` in Theorem 1.2). (Note that when `v^b` is harmonic, radial mollification preserves `v^b` away from `\tilde{\Omega}_{q+1}`, though `V_q = 0` itself does not hold.)
- **Lean counterexample (`Papers/arxiv-2403.09356/BoundaryObstruction.lean`)**:
  - `Papers.arxiv_2403_09356.counterexample_prop2_outer_nonvanishing`: on `\Omega = B_1(0)` (`n \ge 2`) with the harmonic potential `v^b(x) = x_0^2 - x_1^2`, smooth barrier `\psi(x) = 1 - \Vert x\Vert^2` (`\psi > 0` in `\Omega`, `\psi = 0` on `\partial\Omega`), and `\delta_1 = 1/3`, any function `V_q` satisfying (4.18) (`V_q = v^b` where `\psi(x) \le \frac{3}{2}\delta_1`) cannot vanish identically on `\Omega \setminus \tilde{\Omega}_{q+1}`.
- **Amended proof step (`Papers/arxiv-2403.09356/CutoffStepTwo.lean`, `CutoffPropTwo.lean`)**:
  - Proposition 4.2 itself holds without change to its statement. Rather than invoking `V_q = 0`, `cutoffStep_next_deficit_bound` (`Papers/arxiv-2403.09356/CutoffStepTwo.lean`) estimates `\frac{1}{2}\eta^2(1 - \eta^2)\nabla(\tilde{v} - V_q)\otimes\nabla(\tilde{v} - V_q)` directly on the transition region via `C^2` mollification (`abs_mollifyScalar_sub_le_of_d2` and `norm_fderiv_mollifyScalar_sub_le_of_d2`), yielding the bound `M_b^2 l \le M_b^2 \sigma \delta_2 / C_{\mathrm{err}}`, which is absorbed into `C_{\mathrm{err}}` in `Papers.arxiv_2403_09356.prop2` (`Papers/arxiv-2403.09356/CutoffPropTwo.lean`).

## Source & Attribution

- **Title**: *Very weak solutions of the Dirichlet problem for 2-Hessian equation*
- **Author(s)**: Tongtong Li, Guohuan Qiu
- **Copyright**: Copyright © 2025 Tongtong Li, Guohuan Qiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09356 (`arXiv:2403.09356v1`); DOI: https://doi.org/10.1016/j.jde.2025.113577; Journal of Differential Equations
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Carriers

This formalization covers Sections 1–4 of `arXiv:2403.09356v1` (`main.tex`, 1,462 compiled lines, zero figures) strictly inside `namespace Papers.arxiv_2403_09356`.

- **Canonical carriers**: Statements are phrased directly over `EuclideanSpace ℝ (Fin n)`, `Opens (EuclideanSpace ℝ (Fin n))`, `TauCeti.PDE.IsC2AlphaDomain`, `TauCeti.PDE.schauder_boundary_dirichlet_exists_aux`, `𝓓(Ω, ℝ)`, `MeasureTheory.normalizedRadialBump`, `MeasureTheory.radialMollification`, and `MeasureTheory.mollifierCommutator`.
- **Upfront source-discrepancy disclosure**:
  1. **Theorem 1.3 (Section 1, lines 160–166)**: The literal statement assumes `g ∈ C^{0,\kappa}(\partial\Omega)` and asserts the existence of infinitely many `C^{1,\alpha}(\overline{\Omega})` very weak Dirichlet solutions for `\alpha < 1/(1 + n + n^2)`. For any `\alpha \ge 0`, `g(x) = |x_0|` on `\partial B_1(0)` (`n \ge 2`) satisfies every hypothesis of the literal statement yet admits no `C^{1,\alpha}(\overline{\Omega})` solution (`counterexample_mainthm_holder_boundary` in `BoundaryObstruction.lean`). Accordingly, `Papers.arxiv_2403_09356.mainthm` (`MainTheorems.lean`) proves the amended theorem under `g ∈ C^{2,\kappa}(\overline{\Omega})` (`IsC2AlphaOn Ω κ g`), matching the hypothesis used in Section 4 (line 880) of the source.
  2. **Proposition 4.2 proof step (Section 4, lines 1330–1332)**: The proof asserts `V_q = 0` on `\Omega \setminus \tilde{\Omega}_{q+1}` to drop a mixed gradient term, whereas condition (4.18) (line 1054) stipulates `V_q = v^b` there (`counterexample_prop2_outer_nonvanishing` in `BoundaryObstruction.lean`). Proposition 4.2 itself remains valid: `cutoffStep_next_deficit_bound` (`CutoffStepTwo.lean`) and `prop2` (`CutoffPropTwo.lean`) bound that term directly by `M_b^2 l \le M_b^2 \sigma \delta_2 / C_{\mathrm{err}}`. See `## Formalization Notes` for details.

- **Polynomial boundary datum in Theorem 1.2**: Theorem `Papers.arxiv_2403_09356.mainthm2` (`MainTheorems.lean`) produces the explicit harmonic polynomial `g(x) = C(x_0^2 - x_1^2)` belonging to `C^{2,\kappa}(\overline{\Omega})` (and hence restricting to `C^{2,\kappa}(\partial\Omega)` as stated in Theorem 1.2).

## Section-to-Module Architecture

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2403_09356/Defs.lean) | §1, §2.1–2.2, §3 | Partial derivatives, `gradOuter`, `symGrad`, `sigma2`, `sigma2Coeff`, Newton inequality (`sigma2_le_newton`), `IsVeryWeakSolution`, `IsVeryWeakDirichletSolution`, `IsC1AlphaOn`, `IsC1AlphaVecOn`, `IsC2AlphaOn` |
| [Params.lean](Papers/arxiv_2403_09356/Params.lean) | §3 Step 4, §4 Step 4 | Parameter sequences `deltaSeq`, `lambdaSeq`, `stepFreq`, `exists_iteration_params_holder`, `exists_iteration_params`, Hölder interpolation, `exists_c1alpha_limit` |
| [MatrixDecomp.lean](Papers/arxiv_2403_09356/MatrixDecomp.lean) | §3 Steps 1–2 (Lemmas 3.3–3.4) | `symDim`, `rankOneMat`, `exists_local_rankOne_decomp` (Lemma 3.4), `exists_compact_rankOne_decomp` (Lemma 3.3), `C^3` composition bounds |
| [Mollification.lean](Papers/arxiv_2403_09356/Mollification.lean) | §2.4 (2.6)–(2.8), §3 | `mollifyScalar`/`Vec`/`Mat`, `C^0`–`C^2`/Hölder bounds, quadratic commutator (`norm_iteratedFDeriv_mollifierCommutator_scalar_le_of_contDiffOn`), McShane–Whitney extension |
| [EllipticSolvers.lean](Papers/arxiv_2403_09356/EllipticSolvers.lean) | §3 Part 1, §4 Part 1 & Step 1 | `exists_poisson_c2alpha_solution`, `pos_on_of_neg_laplacian_pos_and_zero_frontier`, `exists_harmonic_c2alpha_dirichlet_solution`, `levelSetCutoff`, `smoothTrunc`, `exists_harm_d3_bound_const` |
| [CorrugationProfiles.lean](Papers/arxiv_2403_09356/CorrugationProfiles.lean) | §2.3 (2.4)–(2.5) | Profiles `phi1`, `phi2`, `gamma1`, `gamma2`, fundamental identity `gamma_relation`, derivative bounds up to order 3 |
| [CorrugationStep.lean](Papers/arxiv_2403_09356/CorrugationStep.lean) | §3 Steps 1–3, §4 Steps 2–3 | `corrugationV`, `corrugationW`, `corrugationError`, `corrugation_error_identity`, `corrugationStepPair`, `C^0`–`C^3` estimates |
| [Structural.lean](Papers/arxiv_2403_09356/Structural.lean) | §2.1 (2.1)–(2.3), §3 Part 1 (3.2)–(3.4) | `linearOpL`, `SolvesLinearOpLWeak`, `divergence_free_sigma2Coeff`, `integral_sigma2Coeff_mul_symGrad_eq_zero`, `isVeryWeakSolution_of_contDiffOn_two`, `isVeryWeakSolution_of_solvesLinearOpLWeak_and_decomp` |
| [BoundaryObstruction.lean](Papers/arxiv_2403_09356/BoundaryObstruction.lean) | §1 (Theorem 1.3), §4 (Proposition 4.2) | `holderOnWith_abs_coord`, `no_c1_extension_abs_first_coord_on_unitBall`, `not_exists_c1alpha_veryWeakDirichletSolution_abs_coord`, `counterexample_mainthm_holder_boundary`, `counterexample_prop2_outer_nonvanishing` |
| [ConvexIntegrationProp.lean](Papers/arxiv_2403_09356/ConvexIntegrationProp.lean) | §3 Step 3 (Proposition 3.5) | First-derivative mollification error, `convexIntegration_stage_step`, Proposition 3.5 (`prop1`) |
| [ConvexIntegrationPrep.lean](Papers/arxiv_2403_09356/ConvexIntegrationPrep.lean) | §3 Steps 2 & 4 | `Prop1Step`, `smooth_reg_and_extension`, `exists_params_thm1`, `pre_iter_prop1`, `c1alpha_limit_from_bounds` |
| [ConvexIntegrationThm.lean](Papers/arxiv_2403_09356/ConvexIntegrationThm.lean) | §3 (Theorem 3.1), §3 Parts 1–2 | Theorem 3.1 (`thm1`) and interior existence (`exists_c1alpha_veryWeakSolution`) |
| [CutoffStepZero.lean](Papers/arxiv_2403_09356/CutoffStepZero.lean) | §4 Steps 1–3 | Indicator mollification, level-set cutoffs, zero-amplitude preservation, `cutoffStageZero_amp_props`, `cutoff_corrugation_iter_bounds` |
| [CutoffProp.lean](Papers/arxiv_2403_09356/CutoffProp.lean) | §4 Step 2 | Stage-zero cut-off approximation (`exists_cutoff_stage_zero`) |
| [CutoffStep.lean](Papers/arxiv_2403_09356/CutoffStep.lean) | §4 Step 3 | `DomainAssm`, `StageAssm`, `cPsi1`, `cPsi2`, `cA`, `cDq`, `cTildeD`, `cV0`, `cW0`, `cutoffStep_s1_props`, `cutoffStep_U1_F_bounds` |
| [CutoffStepTwo.lean](Papers/arxiv_2403_09356/CutoffStepTwo.lean) | §4 Step 3 | Patched amplitude `cAmp`, `C^3` amplitude estimates, `(cV0, cW0)` bounds, `cutoffStep_next_deficit_bound` |
| [CutoffPropTwo.lean](Papers/arxiv_2403_09356/CutoffPropTwo.lean) | §4 Step 3 (Proposition 4.2) | Cut-off stage induction Proposition 4.2 (`prop2`) |
| [MainTheorems.lean](Papers/arxiv_2403_09356/MainTheorems.lean) | §1 (Theorems 1.2–1.3), §4 (Theorem 4.1) | `mainthm3`, repaired `mainthm`, and `mainthm2` |
| [../arxiv-2403.09356.lean](Papers/arxiv_2403_09356/) | — | Public entrypoint re-exporting all 18 modules |

## Compiled Source Correspondence

| Source Label / Item | `main.tex` Lines | Lean Declaration(s) |
|:--- |:--- |:--- |
| Equation (1.1) | 105–107 | `Papers.arxiv_2403_09356.sigma2` |
| Definition 1.1, Equation (1.2) | 122–132 | `IsVeryWeakSolution`, `sigma2Coeff`, `IsVeryWeakDirichletSolution` |
| Theorem 1.2 | 153–159 | `Papers.arxiv_2403_09356.mainthm2` |
| Theorem 1.3 | 160–166 | `Papers.arxiv_2403_09356.mainthm` (repaired), `counterexample_mainthm_holder_boundary` |
| Equations (2.1)–(2.3) | 184–192 | `isVeryWeakSolution_of_contDiffOn_two` |
| Equations (2.4)–(2.5) | 228–238 | `gamma_relation`, `abs_gamma1_le`–`abs_iterate_deriv_two_s_iterate_deriv_gamma2_le` |
| Equations (2.6)–(2.8) | 250–254 | `abs_mollifyScalar_le`, `abs_mollifyScalar_sub_le_of_fderiv`, `norm_iteratedFDeriv_mollifierCommutator_scalar_le_of_contDiffOn` |
| Equations (3.2)–(3.4) | 264–295 | `linearOpL`, `SolvesLinearOpLWeak`, `solvesLinearOpLWeak_smul_one`, `isVeryWeakSolution_of_solvesLinearOpLWeak_and_decomp` |
| Theorem 3.1, Equations (3.6)–(3.8) | 314–327 | `Papers.arxiv_2403_09356.thm1`, `exists_c1alpha_veryWeakSolution` |
| Lemma 3.3 | 357–366 | `Papers.arxiv_2403_09356.exists_compact_rankOne_decomp` |
| Lemma 3.4 | 468–477 | `Papers.arxiv_2403_09356.exists_local_rankOne_decomp` |
| Proposition 3.5 | 584–597 | `Papers.arxiv_2403_09356.prop1` |
| Theorem 4.1 | 871–876 | `Papers.arxiv_2403_09356.mainthm3` |
| Proposition 4.2 | 1045–1066 | `Papers.arxiv_2403_09356.prop2` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2403_09356'
lake exe axioms --module 'Papers.arxiv_2403_09356'
```
