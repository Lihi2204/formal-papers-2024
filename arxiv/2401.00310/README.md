# Iterative Approximations of Periodic Trajectories for Nonlinear Systems with Discontinuous Inputs

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander Zuyev and Peter Benner, *"Iterative approximations of periodic trajectories for nonlinear systems with discontinuous inputs"* (`arXiv:2401.00310v4`).

## Source & Attribution

- **Title**: *Iterative approximations of periodic trajectories for nonlinear systems with discontinuous inputs*
- **Author(s)**: Alexander Zuyev, Peter Benner
- **Copyright**: Copyright © 2025 Alexander Zuyev, Peter Benner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.00310 (`arXiv:2401.00310v4`); DOI: https://doi.org/10.1109/LCSYS.2025.3579409; IEEE Control Systems Letters, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled mathematical definition, operator construction, lemma, theorem, remark, and discrete algorithm specification in `Periodic_Caratheodory-preprint.tex` (`arXiv:2401.00310v4`) is formalized inside `namespace Papers.arxiv_2401_00310` and exported through `Papers/arxiv_2401_00310.lean`.
- Canonical shared carriers are used throughout: `EuclideanSpace ℝ (Fin n)` for $\mathbb{R}^n$, `Matrix (Fin n) (Fin n) ℝ` with the induced Euclidean operator norm (`Matrix.Norms.L2Operator` and `Matrix.toEuclideanCLM`), `C(Set.Icc (0 : ℝ) τ, EuclideanSpace ℝ (Fin n))` for $X = C([0, \tau]; \mathbb{R}^n)$, `NormedSpace.exp` for $e^{tA}$, `Dynamics.ltvStateTransition` for the variational fundamental matrix $\Phi_x(t)$, and `TauCeti.HasKantorovichConditionOn` (`PaperLib.Optimization.SecondOrder.NewtonKantorovich`) for the Banach-space Newton–Kantorovich theorem.
- Empirical Maple 2020 simulation outputs in Section 4 (Figure 1 and Table 1) and the prose discussion in Section 5 (*Conclusions and future work*) are not formal theorem statements; all mathematical models, bang-bang control parameterizations (4.3)–(4.5), discrete iteration recurrences (Algorithms 1 and 2), and discrete integral residuals (4.6) from Section 4 are formalized.
- A minor typesetting discrepancy in equation (4.1) regarding missing parentheses around the Arrhenius rate factor in the equilibrium remark is documented in [Formalization Notes](#formalization-notes), with both the literal formula (and disproof of $g(0) = 0$ for the hydrolysis parameters) and the intended factored form formalized.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2401_00310.lean` | Top-level export umbrella for the paper formalization |
| `Papers/arxiv_2401_00310/Defs.lean` | State/trajectory Banach spaces (`StateVec`, `TrajSpace`, `zeroInitSubspace`, `TrajectoryInDomain`), $L^\infty[0,\tau]$ admissible controls (`IsAdmissibleControl`), Carathéodory solutions and variation of constants (1.1)–(1.4), affine boundary conditions (2.1)–(2.4), Picard operator $\mathcal{F}$, and simple iteration sequence |
| `Papers/arxiv_2401_00310/SimpleIteration.lean` | Periodic extension (`periodicExtendTraj`), linear periodic BVP existence/uniqueness, fixed-point equivalence, Fréchet differentiability of $\mathcal{F}$ (2.5)–(2.6), **Theorem 2.1**, and **Remarks 2.2–2.3** (2.7)–(2.8) |
| `Papers/arxiv_2401_00310/VariationalLemmas.lean` | Periodic defect operator $P(x) = \mathcal{F}(x) - x$ (3.1), linearized derivative $P'(x)$ and exponential reformulation (3.4), fundamental matrix $\Phi_x(t)$ (3.6), **Lemma 3.1** (`\label{lemma_X}`, (3.10)), and **Lemma 3.2** (`\label{lemma_Y}`, $(A5)$, (3.11), Appendix (A.1)) |
| `Papers/arxiv_2401_00310/DefectInverse.lean` | Nonhomogeneous variational solution (3.5), explicit inverse $[P'(x)]^{-1}$ (3.7)–(3.8), two-sided invertibility (`periodicDefectDerivEquiv`), intermediate norm estimates (3.13), and **Lemma 3.3** (`\label{lemma_Pinv}`, (3.12)) |
| `Papers/arxiv_2401_00310/NewtonKantorovichModified.lean` | General Banach-space modified Newton iteration convergence and geometric error rate bound under `TauCeti.HasKantorovichConditionOn` |
| `Papers/arxiv_2401_00310/NewtonHessian.lean` | Assumption $(A6)$ (`HasHessianBoundOn`), component Hessian matrices, and bilinear Hessian norm estimate (A.6) |
| `Papers/arxiv_2401_00310/NewtonBounds.lean` | Constants $\rho_0(x, u)$ and $\rho_2$ (3.14)–(3.15), Appendix defect bound (A.3), periodic zeros of $P$, first Fréchet derivative $P'(x)$, and boundary lifting `periodicBoundaryLiftCLM` |
| `Papers/arxiv_2401_00310/NewtonDerivatives.lean` | Second Fréchet derivative $P''(x)$ (A.4)–(A.7), norm estimate $\|P''(x)\| \le \rho_2$ (A.8), and mean-value Lipschitz bound on $P'$ |
| `Papers/arxiv_2401_00310/NewtonMethod.lean` | Modified and classical Newton sequences (3.2)–(3.3) and **Theorem 3.4** (`\label{thm_NK}`, (3.16)–(3.19)) |
| `Papers/arxiv_2401_00310/NewtonWitness.lean` | Concrete non-degenerate non-vacuity witness (`exists_nondegenerate_newton_kantorovich_witness`) for Theorem 3.4, Lemmas 3.1–3.3, and Theorem 2.1 |
| `Papers/arxiv_2401_00310/ChemicalReaction.lean` | Non-isothermal chemical reaction system (4.1)–(4.2), autonomous fundamental matrix $\Phi_{x^{(0)}}(t) = e^{t(A + g'(0))}$, Algorithms 1 and 2, discrete residual (4.6), and bang-bang controls (4.3)–(4.5) |
| `Papers/arxiv_2401_00310/ChemicalReactionTransition.lean` | Bridge theorem identifying `Dynamics.ltvStateTransition` with `autonomousFundamentalMatrix` |

## Statement Correspondence

| Paper Result (`Periodic_Caratheodory-preprint.tex`) | Lean Declaration (`Papers.arxiv_2401_00310.*`) |
|---|---|
| Variation of constants equivalence (1.1)–(1.3) | `isCaratheodorySolution_iff_isVariationOfConstantsSolution` |
| Periodic extension $\tilde x(t)$ solving (1.3) on $\mathbb{R}$ (Sec. 1) | `periodicExtendTraj`, `periodicExtendTraj_periodic`, `continuous_periodicExtendTraj`, `periodicExtendTraj_eq_variationOfConstants` |
| Linear periodic BVP uniqueness under $(A1)$ (Sec. 1, (1.4)) | `existsUnique_linear_periodic_caratheodorySolution` |
| Fixed-point characterization of (1.1), (2.1) via $\mathcal{F}$ (2.3)–(2.4) | `isCaratheodorySolution_and_satisfiesAffineBC_iff_fixedPoint` |
| Fréchet derivative $\mathcal{F}'(x)$ and norm bound (2.5)–(2.6) | `hasFDerivAt_picardBoundaryOperator`, `opNorm_picardBoundaryDerivCLM_le` |
| **Theorem 2.1** | `existsUnique_solution_and_tendsto_simpleIterSeq` |
| **Remark 2.2** ($x^{(0)} \equiv 0$ first iterate) | `first_simpleIter_zero_is_linear_solution` |
| **Remark 2.3** (periodic reduction, $\|\mathcal{B}\|_0 = 1$, (2.7)–(2.8)) | `boundaryMatrix_periodicBoundaryFunctional`, `det_boundaryMatrix_periodicBoundaryFunctional_ne_zero_iff`, `restrictedBoundaryNorm_periodicBoundaryFunctional`, `boundaryConstFunctional_periodicBoundaryFunctional_eq`, `boundaryConstDeriv_periodicBoundaryFunctional_eq` |
| **Lemma 3.1** (`\label{lemma_X}`, (3.10)) | `norm_fundamentalMatrix_le_phiLBound`, `norm_inv_fundamentalMatrix_le_phiLBound` |
| **Lemma 3.2** (`\label{lemma_Y}`, $(A5)$, (3.11), Appendix (A.1)) | `det_variationalMatrix_ne_zero`, `inv_variationalMatrix_eq_neg_tsum`, `norm_inv_variationalMatrix_le` |
| **Lemma 3.3** (`\label{lemma_Pinv}`, (3.12)–(3.13)) | `periodicDefectDerivEquiv`, `norm_periodicDefectDerivInvCLM_le_of_norm_const`, `norm_variationalConst_le`, `norm_periodicDefectDerivInvCLM_le` |
| Appendix bounds (A.3), (A.6)–(A.8) | `norm_periodicDefectOperator_le_newtonBoundRho0`, `norm_hessian_apply_le`, `hasFDerivAt_periodicDefectDerivCLM`, `norm_periodicDefectSecondDerivCLM_le` |
| **Theorem 3.4** (`\label{thm_NK}`, (3.16)–(3.19)) | `newton_kantorovich_periodic`, `exists_nondegenerate_newton_kantorovich_witness` |
| Chemical reactor model, Jacobians at $0$, & nonresonance (4.1)–(4.2) | `ChemReactionParams`, `chemLinearMatrix`, `chemNonlinearity`, `chemNonlinearityFactored`, `hasFDerivAt_chemNonlinearity_zero`, `hasFDerivAt_chemNonlinearityFactored_zero`, `hydrolysisParams`, `hasNonresonantPeriod_hydrolysisParams` |
| Autonomous fundamental matrix $\Phi_{x^{(0)}}(t) = e^{t(A+g'(0))}$ | `autonomousFundamentalMatrix`, `hasDerivAt_autonomousFundamentalMatrix`, `inv_autonomousFundamentalMatrix` |
| **Algorithm 1**, **Algorithm 2**, residual (4.6) | `alg1Iter`, `alg1Iter_periodic`, `alg2Iter`, `alg2Step_of_alg2Defect_eq_zero`, `discreteIntegralResidual`, `discreteNodeResidual_alg1Step` |
| Bang-bang controls (4.3)–(4.5) | `bangBangControl`, `isAdmissibleControl_bangBangControl`, `chemBangBangControl`, `chemBangBangControl_mem_chemControlBox` |

## Formalization Notes

This document records minor discrepancies observed in the compiled LaTeX source
`Periodic_Caratheodory-preprint.tex` (`arXiv:2401.00310v4`) during
formalization.

### 1. Missing Parentheses in the Chemical Reaction Nonlinearity (Equation (4.1))

- **Location**: `Periodic_Caratheodory-preprint.tex:464-470` (`arXiv:2401.00310v4`), Section 4,
  equation `(4.1)` and the subsequent equilibrium remark.
- **Compiled text**: Equation `(4.1)` displays
  $$g(x) = \begin{pmatrix} k_1 e^{-\varkappa} - (x_1+1)^\gamma e^{-\varkappa/(x_2+1)} \\ k_2 e^{-\varkappa} - (x_1+1)^\gamma e^{-\varkappa/(x_2+1)} \end{pmatrix},$$
  and line 470 states: *"This system admits the trivial equilibrium $x_1 = x_2 = 0$ for $u(t) \equiv 0$, which corresponds to steady-state reactor operation."* Equation `(4.2)` (`\label{parameters}`, lines 478–479) specifies $k_1 = 5.819 \cdot 10^7$ and $k_2 = -8.99 \cdot 10^5$.
- **Discrepancy**: Under the literal formula displayed in `(4.1)`, evaluating at $x = (0, 0)^\top$ yields
  $$g(0) = \begin{pmatrix} (k_1 - 1) e^{-\varkappa} \\ (k_2 - 1) e^{-\varkappa} \end{pmatrix},$$
  which vanishes if and only if $k_1 = 1$ and $k_2 = 1$, and is nonzero for the hydrolysis parameter set `(4.2)`.
- **Formalization & Repair** (in `Papers/arxiv_2401_00310/ChemicalReaction.lean`, proved under standard Lean axioms):
  - The literal formula from `(4.1)` is formalized as `Papers.arxiv_2401_00310.chemNonlinearity`, with exact characterization `Papers.arxiv_2401_00310.chemNonlinearity_zero_eq_zero_iff` ($g(0) = 0 \iff k_1 = 1 \wedge k_2 = 1$) and explicit counterexample `Papers.arxiv_2401_00310.chemNonlinearity_hydrolysisParams_zero_ne_zero` showing $g(0) \neq 0$ for `hydrolysisParams`.
  - The intended factored form from the cited non-isothermal reactor model (Zuyev–Seidel-Morgenstern–Benner 2017),
    $$g_{\mathrm{fact}}(x) = \begin{pmatrix} k_1 \bigl(e^{-\varkappa} - (x_1+1)^\gamma e^{-\varkappa/(x_2+1)}\bigr) \\ k_2 \bigl(e^{-\varkappa} - (x_1+1)^\gamma e^{-\varkappa/(x_2+1)}\bigr) \end{pmatrix},$$
    is formalized as `Papers.arxiv_2401_00310.chemNonlinearityFactored`, with `Papers.arxiv_2401_00310.chemNonlinearityFactored_zero` proving $g_{\mathrm{fact}}(0) = 0$ for all parameter values.
