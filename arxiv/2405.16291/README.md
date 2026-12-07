# Transparent Boundary Condition and Its High Frequency Approximation for the 2D Schrödinger Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Samardhi Yadav and Vishal Vaibhav,
*"Transparent boundary condition and its high frequency approximation for the Schrödinger equation
on a rectangular computational domain"* (`arXiv:2405.16291v1`, submitted 2024-05-25), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer strictly to the compiled source of Samardhi Yadav and Vishal Vaibhav,
*"Transparent boundary condition and its high frequency approximation for the Schrödinger equation
on a rectangular computational domain"* (`arXiv:2405.16291v1`, `fse2d_sq_lb_v1.tex`, submitted
2024-05-25).

1. **Section 3, Lobatto mass matrix entries `\eqref{eq:sys-mat-1d}` (`fse2d_sq_lb_v1.tex`, lines 875--889)**:
   * **Printed formulas**:
     - For $j, k \ge 2$, Display `\eqref{eq:sys-mat-1d}` lists the off-diagonal entries of
       $M_p = (\mathfrak{m}_{kj})$ as
       $\mathfrak{m}_{k-2, k} = -\frac{1}{\sqrt{(2k-1)(2k-5)}}$ and
       $\mathfrak{m}_{k+2, k} = -\frac{1}{\sqrt{(2k-1)(2k+3)}}$.
     - The summary immediately below `\eqref{eq:sys-mat-1d}` lists only
       $\mathfrak{m}_{00} = \mathfrak{m}_{11} = 2/3$ and
       $\mathfrak{m}_{01} = \mathfrak{m}_{10} = 1/3$ as the remaining nonzero entries.
   * **Note**:
     - Because $\phi_k = c_k (L_k - L_{k-2})$ with $c_k = (2(2k-1))^{-1/2}$ and
       $\int_{-1}^1 L_n^2 = 2 / (2n + 1)$, the inner product $(\phi_{k-2}, \phi_k)_{\mathbb{I}}
       = -c_{k-2} c_k \int_{-1}^1 L_{k-2}^2$ carries an additional $1/(2k - 3)$ factor, so the
       exact entries are $\mathfrak{m}_{k-2, k} = -\frac{1}{(2k-3)\sqrt{(2k-1)(2k-5)}}$ and
       $\mathfrak{m}_{k+2, k} = -\frac{1}{(2k+1)\sqrt{(2k-1)(2k+3)}}$.
     - Moreover, the boundary-interior pairings with $\phi_0 = \frac{1}{2}(L_0 - L_1)$ and
       $\phi_1 = \frac{1}{2}(L_0 + L_1)$ give nonzero entries
       $\mathfrak{m}_{02} = \mathfrak{m}_{20} = \mathfrak{m}_{12} = \mathfrak{m}_{21} = -1/\sqrt{6}$,
       $\mathfrak{m}_{03} = \mathfrak{m}_{30} = 1/(3\sqrt{10})$, and
       $\mathfrak{m}_{13} = \mathfrak{m}_{31} = -1/(3\sqrt{10})$.
   * **Lean witnesses and repairs**:
     - Witnessed at $(2, 4)$ and $(4, 2)$ in
       `Papers.arxiv_2405_16291.lobattoMassMatrix_two_four_ne_unscaled` and
       `lobattoMassMatrix_four_two_ne_unscaled` (`LobattoBasis.lean`).
     - Proved exact formulas in `lobattoMassMatrix_of_two_le`, `lobattoMassMatrix_boundary_eq`,
       `lobattoMassMatrix_zero_two`, `lobattoMassMatrix_one_two`, `lobattoMassMatrix_zero_three`,
       and `lobattoMassMatrix_one_three` (`LobattoBasis.lean`).

2. **Section 4.1, CQ-BDF1 / CQ-BDF2 / CQ-TR history signs (`fse2d_sq_lb_v1.tex`, lines 1178, 1184--1189, 1256, and 1275)**:
   * **Printed formulas**:
     - Lines 1184--1189 define the history matrices $\mathcal{B}_+^{j+1}$ and $\mathcal{B}_-^{j+1}$
       with positive weights multiplying the boundary projections, while lines 1178, 1256, and 1275
       write $+\mathcal{B}_+^{j+1} + \mathcal{B}_-^{j+1}$ on the right-hand side after dividing the
       time-stepped ODE by $i\rho$.
   * **Note**:
     - In `\eqref{eq:linear-sys-hf}`, the nonlocal terms appear on the right-hand side as
       $-e^{-i\pi/4}(\dots)\partial_t^{1/2}\hat{U} - \frac{i}{2}e^{i\pi/4}(\dots)\partial_t^{-1/2}\hat{U}$.
       Moving the $k = 0$ implicit terms to the left-hand side and dividing by $i\rho$ leaves
       $-\mathcal{B}_+^{j+1} - \mathcal{B}_-^{j+1}$ on the right-hand side.
   * **Lean witness and repairs**:
     - Witnessed for $N_1 = N_2 = 1$, $\Omega_i = (-1, 1)^2$, $\rho = 1$, and a nonzero initial
       history step in `erratum_cqBDF1_history_sign_counterexample` (`Discretization.lean`), and
       proved with the exact $-\mathcal{B}_+ - \mathcal{B}_-$ signs in `cqBDF1_step_equiv`,
       `cqBDF2_step_equiv`, and `cqTR_step_equiv` (`Discretization.lean`).

3. **Section 5.2.1, NP-BDF1 auxiliary elimination sign `\eqref{eq:sys-aux-1}` (`fse2d_sq_lb_v1.tex`, lines 2468 and 2473)**:
   * **Printed formula**:
     - Eliminating $\hat{\mathcal{C}}^{j+1,j}$ and $\hat{\mathcal{C}}^{j,j+1}$ from
       `\eqref{eq:ls-auxi-np-disc}` (lines 2433--2444), `\eqref{eq:sys-aux-1}` writes
       $(M_1 + \alpha_1^{-2} S_1 + \alpha_1^{-1} \varpi^{(1/2)}\Lambda_1)\hat{\mathcal{A}}_2^{j+1,j}
       = M_1\hat{\mathcal{A}}_2^{j,j} - \alpha_1^{-1}(\mathbf{b}^\top \mathcal{G}_K \otimes I_1)\hat{\mathcal{C}}^{j,j}$
       and symmetrically $-\alpha_2^{-1}\hat{\mathcal{C}}^{j,j}(\mathcal{G}_K \mathbf{b} \otimes I_2)$
       (writing unbarred $b_0, \mathbf{b}$ where the scaled $\bar{b}_0, \bar{\mathbf{b}}$ of
       `\eqref{eq:bdf1-main-np}` are intended).
   * **Note**:
     - Substituting $\hat{\mathcal{C}}^{j+1,j}$ into
       $M_1\hat{\mathcal{A}}_2^{j,j} - \alpha_1^{-1}[\bar{b}_0 \Lambda_1\hat{\mathcal{A}}_2^{j+1,j}
       - (\bar{\mathbf{b}}^\top \otimes I_1)\hat{\mathcal{C}}^{j+1,j}]$ reverses the double minus
       sign on the history term, giving
       $+\alpha_1^{-1}(\bar{\mathbf{b}}^\top \mathcal{G}_K \otimes I_1)\hat{\mathcal{C}}^{j,j}$
       and $+\alpha_2^{-1}\hat{\mathcal{C}}^{j,j}(\mathcal{G}_K \bar{\mathbf{b}} \otimes I_2)$.
   * **Lean witness and repairs**:
     - Witnessed for $K = 1$, $N_1 = N_2 = 1$, $\Omega_i = (-1, 1)^2$, $\Delta t = 1$,
       $\hat{\mathcal{C}}^{j,j} = I$ in `erratum_npBDF1_aux_sign_counterexample`
       (`NovelPadeSchemes.lean`), and proved with the repaired $+$ sign in
       `npBDF1_aux_elimination` and `npBDF1_aux_elimination_right` (`NovelPadeSchemes.lean`).

4. **Appendix A, Kronecker grouping and block indexing (`fse2d_sq_lb_v1.tex`, lines 3386--3454)**:
   * **Printed formulas**:
     - Display `\eqref{eq:vec-main-sys-hf}` (lines 3402--3413) folds the $d_k$ corner terms into
       $\gamma_{k,1} = -e^{-i\pi/4}\sqrt{\beta_1}(b_k + i\frac{1}{2}\beta_2 d_k)$ multiplying
       $(M_2 \otimes I_1)\hat{\mathcal{A}}_{k,1}$ and $\gamma_{k,2}$ multiplying
       $(I_2 \otimes M_1)\hat{\mathcal{A}}_{k,2}$, rather than keeping the $d_k$ terms on
       $(S_2 \otimes I_1)$ and $(I_2 \otimes S_1)$ as required by the matrix semi-discrete system
       `\eqref{eq:linear-sys-hf-pade}`.
     - Lines 3428 and 3448 write block index $K + k + 1$ for $k = 0, \dots, K$, colliding at $k = 0$
       with block $K + 1$ of the first family $\mathcal{V}_{k+1}$ instead of $K + k + 2$ (as
       defined on lines 3371--3377 and in the off-diagonal first row on line 3437).
   * **Lean witnesses and repairs**:
     - Witnessed in `erratum_appendixA_dk_kronecker_mismatch` and directly on `AppendixABlock`,
       `AppendixABlock.toFin`, `appendixABlockEntry`, and `appendixAMatrix` in
       `erratum_appendixA_block_index_mismatch` (showing that at $k = 0$ the printed index
       $K + 0 + 1$ points to `.aux1 ⟨K - 1, _⟩` rather than `.aux02` at $K + 2$, whose diagonal and
       column-`.main` subblocks are distinct), and proved cleanly with separate
       $(M_2 \otimes I_1)$ / $(S_2 \otimes I_1)$ terms in `appendixA_kronecker_main_eq` and
       `appendixA_ode_equiv` (`AutonomousAndStability.lean`).

5. **Minor typographical subscripts, time indices, and overbars (notation only; corrected quietly in the formalization)**:
   * On line 1145, the CQ-TR closed-form sign reads $\omega_k^{(1/2)} = (-1)^j \omega_k^{(-1/2)}$
     instead of $(-1)^k \omega_k^{(-1/2)}$ (the generating recurrence on lines 1155--1158 gives
     $(-1)^k$, proved in `cqWeightTR_half_eq_neg_one_pow_mul` in `Discretization.lean`).
   * On lines 1226--1233 (Remark 1) and lines 1668--1675 (Remark 3), the rank-1 outer-product
     expansions of $\mathcal{B}_-^{j+1}$ print $+$ subscripts on the segment vectors instead of
     $-$ (`cqHistoryNeg_eq_vecMulVec` in `Discretization.lean` and `cpHistoryNeg_eq_vecMulVec` in
     `PadeSchemes.lean`).
   * On line 2440 (`\eqref{eq:ls-auxi-np-disc}`, NP-BDF1 $\hat{\mathcal{A}}_1^{j,j+1}$ uneliminated
     equation), the RHS writes $\hat{\mathcal{A}}_1^{j,j+1} M_2$ instead of
     $\hat{\mathcal{A}}_1^{j,j} M_2$ (`npBDF1_aux_elimination_right` in `NovelPadeSchemes.lean`).
   * On line 2569 (and Step 2 line 2729) in NP-TR $\mathcal{B}_{a_1}^{j+1/2}$ (`\eqref{eq:sys-main-2}`),
     the difference term prints $\frac{1}{2}(\hat{\Phi}_1^{j+1,j} - \hat{\Phi}_1^{j,j})$ instead of
     $\frac{1}{2}(\hat{\Phi}_1^{j,j+1} - \hat{\Phi}_1^{j,j})$ (cf. `\eqref{eq:tr-aux-np}` line 2544,
     `\eqref{eq:tr-aux2-np}` line 2594, and line 2662; `npTR_main_elimination` in
     `NovelPadeSchemes.lean`).
   * On line 2579 (and Step 2 line 2739) in NP-TR $\mathcal{B}_{a_2}^{j+1/2}$, the second term
     repeats $\hat{\mathcal{A}}_2^{j+1,j}$ instead of $\hat{\mathcal{A}}_2^{j,j}$
     (`npTR_main_elimination` in `NovelPadeSchemes.lean`).
   * Several intermediate CP and NP displays (lines 1577--1586, 2373--2377, 2395--2397, 2437--2442,
     2468, 2473, 2568--2579, 2608--2614, 2638--2643, 2669--2675, 2699--2705, and 2728--2739) omit
     the overbars on the $\rho$-scaled Padé coefficients $\bar{b}_0, \bar{\mathbf{b}}, \bar{\mathbf{d}}$
     introduced in `\eqref{eq:bdf1-main-np}` and `\eqref{eq:tr-main-np}`, and lines 2683--2688 omit
     the subscript $2$/$1$ on $\hat{\Phi}$ and the boundary projections $\Lambda_2$/$\Lambda_1$ on
     $\hat{\mathcal{A}}_1^{j,j}$/$\hat{\mathcal{A}}_2^{j,j}$ (`npTR_phi_elimination_left` and
     `npTR_phi_elimination_right` in `NovelPadeSchemes.lean`).

## Source & Attribution

- **Title**: *Transparent boundary condition and its high frequency approximation for the Schr\"odinger equation on a rectangular computational domain*
- **Author(s)**: Samardhi Yadav, Vishal Vaibhav
- **Copyright**: Copyright © 2024 Samardhi Yadav, Vishal Vaibhav (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16291 (`arXiv:2405.16291v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical derivations, variational discretizations, algebraic
eliminations, discrete solvability theorems, and exact wavepacket benchmarks in Sections 1--6 and
Appendix A of `arXiv:2405.16291v1`:

- **Continuous DtN maps, high-frequency approximation, and Padé ODEs (Sections 1--2)**:
  rectangular geometry `RectDomain`, phase identities for $e^{\pm i\pi/4}$, Riemann--Liouville
  half-derivative and half-integral operators (`halfTimeIntegral`, `halfTimeDeriv`), binomial
  series coefficients for high-frequency asymptotic expansions, corner cancellation yielding
  $\frac{3}{2}e^{-i\pi/4}\partial_t^{1/2}u$, two-time auxiliary system compatibility, diagonal
  Padé rational approximants $R_K^{(\pm 1/2)}(z)$, Vieta trigonometric identity proving
  $d_0 = \frac{1}{2K+1} > 0$, exact integral solutions (`padeAuxIntegral1`, `padeAuxIntegral2`,
  `padeCornerPsi12`, `padeCornerPsi21`) with differentiation and transpose symmetry, Padé DtN
  Laplace exponential responses, and 1D free Schrödinger propagation for the two-time auxiliary
  fields.
- **Lobatto spectral-Galerkin basis, 1D/2D variational formulations, and matrix fractional calculus (Section 3)**:
  affine reference coordinates (`rectRefMapX1`, `rectRefMapX2`), Lobatto polynomials `lobattoPoly`
  built directly on `Polynomial.legendre`, endpoint values, exact closed-form entries of the
  stiffness matrix $S_N$ and pentadiagonal mass matrix $M_N$ (via integration on $[-1, 1]$),
  positive definiteness of $M_N$, positive semidefiniteness of $S_N$ and $\Lambda_N$, 2D
  tensor-product expansions `lobattoExpansion2D`, boundary/corner restriction identities, 1D and 2D
  integration-by-parts theorems (`variational_form_1d_lobattoExpansion1D`,
  `variational_form_2d_lobattoExpansion2D`), and matrix/linear-map commutation with
  `halfTimeIntegral` and `halfTimeDeriv`.
- **High-frequency semi-discrete system, CQ, and Conventional Padé schemes (Section 4)**:
  exact variational equivalence between the boundary- and corner-substituted 2D Lobatto-Galerkin
  weak form `SatisfiesHFWeakForm` and the HF semi-discrete system `SatisfiesHFSemiDiscrete`
  (`hf_variational_to_semiDiscrete`, `hf_variational_to_semiDiscrete_nonvacuous`), CQ weights
  (`cqWeightBDF1`, `cqWeightBDF2`, `cqWeightTR` with generating-recurrence and closed-form
  equivalence), CQ-BDF1/BDF2/TR discrete step equivalences and Remark 1 rank-1 boundary
  outer-product decompositions, scaled Padé temporal positivity (`cpVarphiPos_pos`,
  `cpVarphiNeg_pos`), CP-BDF1/BDF2/TR auxiliary eliminations (`cpBDF1_elimination`,
  `cpBDF2_elimination`, `cpTR_elimination`), half/full-step auxiliary equivalences, and Remark 3
  rank-1 boundary outer-product decompositions.
- **Exact TBC schemes, Novel Padé elimination, solvability, and Appendix A (Section 5 & Appendix A)**:
  exact variational equivalence between the boundary-substituted 2D and 1D Lobatto-Galerkin weak
  form `SatisfiesTBCWeakForm` and the coupled semi-discrete TBC and segment IVP system
  `SatisfiesTBCSemiDiscrete` (`tbc_variational_to_semiDiscrete`,
  `tbc_variational_to_semiDiscrete_nonvacuous`), nonlocal CQ-BDF1 (`tbcCQBDF1Step_equiv`) and CQ-TR
  (`tbcCQTRStep_equiv`), NP-BDF1/NP-TR main, left/right auxiliary, and corner eliminations plus
  Remark 4 rank-1 history decomposition, repaired Appendix A Kronecker block-matrix autonomous ODE
  equivalence (`appendixA_ode_equiv`) and norm boundedness (`appendixAMatrix_norm_bounded`),
  unconditional coercivity and unique solvability of the 1D segment operators
  (`npSegImplicitMat_isUnit`, `npSegImplicitLeft_unique`, `npSegImplicitRight_unique`) and 2D NP
  step operator (`npImplicitLHS_unique`), and quantitative high-frequency unique solvability of the
  2D CP step operator (`cpImplicitLHS_unique_of_large_rho`).
- **Exact wavepacket solutions and benchmark error functionals (Section 6)**:
  Galilean boost invariance (`schrodingerOp1D_galileanBoost1D`, `schrodingerOp2D_boostedProduct`),
  proofs that 1D/2D chirped-Gaussian and Hermite-Gaussian wavepackets and their finite
  superpositions solve $i\partial_t u + \Delta u = 0$, Test Case IIA/IIB parameter tables,
  relative domain energy $E_{\Omega_i}(t)$, initial energy positivity, and relative $L^2(\Omega_i)$
  evolution/convergence error functionals.

*Scope boundary*: Empirical floating-point plots and runtime tables from Sections 6.2--6.3 (which
summarize numerical experiments computed externally) are not re-executed inside Lean; instead,
the formalization proves the exact PDE solutions, initial energy positivity, and $L^2(\Omega_i)$
metric properties of the error functionals defined in Section 6.

## Section-to-Module Mapping

| Source Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Root umbrella | [`Papers.arxiv_2405_16291`](Papers/arxiv_2405_16291/) | Exports all 14 paper modules |
| Sections 1--2 | [`BoundaryConditions.lean`](Papers/arxiv_2405_16291/BoundaryConditions.lean) | `RectDomain`, `halfTimeDeriv`, `hfCornerElimination`, `IsTwoTimeTBCField`, `padeSqrtApprox`, `padeInvSqrtApprox`, `padeCornerPsi_transpose_eq` |
| Sections 2.3 & 4.2 | [`PadeApproximants.lean`](Papers/arxiv_2405_16291/PadeApproximants.lean) | `sum_padeEta_sq`, `padeD0_eq`, `padeD0_pos`, `cpVarphiPos_eq_padeSqrtApprox`, `cpVarphiPos_pos`, `cpVarphiNeg_pos` |
| Section 2.3 | [`PadeAuxiliaryPDE.lean`](Papers/arxiv_2405_16291/PadeAuxiliaryPDE.lean) | `padeHalfDerivApprox1_exp`, `padeAuxDtNOp2_eq_using_psi12`, `schrodingerOp1D_padeAuxIntegral1`, `schrodingerOp1D_padeAuxIntegral2` |
| Section 3 (1D basis & entries) | [`LobattoBasis.lean`](Papers/arxiv_2405_16291/LobattoBasis.lean) | `lobattoPoly`, `lobattoSpace_eq_degreeLE`, `lobattoStiffnessMatrix_eq`, `lobattoMassMatrix_of_two_le`, `lobattoMassMatrix_two_four_ne_unscaled` |
| Section 3 (1D/2D Galerkin & IBP) | [`LobattoGalerkin.lean`](Papers/arxiv_2405_16291/LobattoGalerkin.lean) | `lobattoMassMatrix_posDef`, `lobattoStiffnessMatrix_posSemidef`, `lobattoExpansion2D`, `variational_form_1d_lobattoExpansion1D`, `variational_form_2d_lobattoExpansion2D` |
| Sections 3, 4.1 & 5 | [`RectFractional.lean`](Papers/arxiv_2405_16291/RectFractional.lean) | `rectRefMapX1`, `rectRefMapX2`, `halfTimeIntegral_halfTimeDeriv_eq`, `hasDerivAt_halfTimeIntegral_matrix`, `halfTimeDeriv_linearMap_matrix` |
| Section 4.1 (HF semi-discrete) | [`HFSemiDiscrete.lean`](Papers/arxiv_2405_16291/HFSemiDiscrete.lean) | `hfSemiDiscreteFPlus`, `hfSemiDiscreteFMinus`, `SatisfiesHFWeakForm`, `SatisfiesHFSemiDiscrete`, `hf_variational_to_semiDiscrete` |
| Section 4.1 (CQ schemes) | [`Discretization.lean`](Papers/arxiv_2405_16291/Discretization.lean) | `cqWeightTR_half_eq_neg_one_pow_mul`, `cqWeightTR_neg_half_closed`, `cqBDF1_step_equiv`, `cqBDF2_step_equiv`, `cqTR_step_equiv`, `cqHistoryPos_eq_vecMulVec`, `erratum_cqBDF1_history_sign_counterexample` |
| Section 4.2 (CP schemes) | [`PadeSchemes.lean`](Papers/arxiv_2405_16291/PadeSchemes.lean) | `cpImplicitLHS`, `cpBDF1_elimination`, `cpBDF2_elimination`, `cpTR_elimination`, `cpTR_auxPadeLeft_fullStep`, `cpHistoryPos_eq_vecMulVec` |
| Section 5 (TBC & NP schemes) | [`NovelPadeSchemes.lean`](Papers/arxiv_2405_16291/NovelPadeSchemes.lean) | `SatisfiesTBCWeakForm`, `SatisfiesTBCSemiDiscrete`, `tbc_variational_to_semiDiscrete`, `npBDF1_main_elimination`, `npBDF1_aux_elimination`, `npTR_main_elimination`, `npTR_aux_elimination`, `npHistory_eq_vecMulVec`, `erratum_npBDF1_aux_sign_counterexample` |
| Section 5.1 & Appendix A | [`AutonomousAndStability.lean`](Papers/arxiv_2405_16291/AutonomousAndStability.lean) | `tbcCQBDF1Step_equiv`, `tbcCQTRStep_equiv`, `appendixA_kronecker_main_eq`, `appendixA_ode_equiv`, `appendixAMatrix_norm_bounded`, `erratum_appendixA_dk_kronecker_mismatch`, `erratum_appendixA_block_index_mismatch` |
| Sections 4.2 & 5.2 (solvability) | [`ImplicitWellPosedness.lean`](Papers/arxiv_2405_16291/ImplicitWellPosedness.lean) | `npSegImplicitMat_isUnit`, `npSegImplicitLeft_unique`, `npSegImplicitRight_unique`, `npImplicitLHS_unique`, `cpImplicitLHS_unique_of_large_rho` |
| Section 6.1 (exact solutions) | [`ExactSolutions.lean`](Papers/arxiv_2405_16291/ExactSolutions.lean) | `schrodingerOp2D_boostedProduct`, `schrodingerOp2D_chirpedGaussianSuperposition`, `schrodingerOp2D_hermiteGaussianSuperposition` |
| Sections 6.1--6.3 (tables & metrics) | [`BenchmarkMetrics.lean`](Papers/arxiv_2405_16291/BenchmarkMetrics.lean) | `chirpedProfileIIA`, `chirpedProfileIIB`, `hermiteProfileIIA`, `hermiteProfileIIB`, `domainL2Energy`, `relativeEvolutionError_triangle`, `maxRelativeEvolutionError` |
| Formalization notes & counterexamples | `## Formalization Notes` | Formalization notes with verified Lean witnesses |
