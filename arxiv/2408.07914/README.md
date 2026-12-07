# On the effect of noise on fitting linear regression models (`arXiv:2408.07914v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, exact finite-sample test-error formulas,
almost-sure and in-probability asymptotics, generalized condition-number monotonicity, and
negative-ridging results in Insha Ullah and A. H. Welsh, *On the effect of noise on fitting linear
regression models* (`JASA-v3.tex`, August 2024 source), proved
under standard Lean axioms inside `namespace Papers.arxiv_2408_07914`.

## Source & Attribution

- **Title**: *On the effect of noise on fitting linear regression models*
- **Author(s)**: Insha Ullah, A. H. Welsh
- **Copyright**: Copyright © 2024 Insha Ullah, A. H. Welsh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.07914 (`arXiv:2408.07914v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  file are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalized theorem is proved unconditionally from the explicit mathematical hypotheses under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Formalized scope covers all theoretical content of `JASA-v3.tex`:
  Section 1.1 (model setup and Sequences I–II), Section 3.1 (estimators, Schur complement,
  almost-sure Gram scaling and shrinkage), Section 3.2 (Theorems 3.1 and 3.2 plus the signal/noise
  component decomposition), Section 3.3 (Theorem 3.3 and equal-endpoints/blow-up behavior), Section
  3.4 (generalized condition number `Matrix.pinvL2CondNumber` and Cauchy interlacing monotonicity),
  Section 3.5 (Theorem 3.4 and normalized-noise rates), and Section 3.6 (Theorem 3.5, optimal ridge
  penalty, and negative optimal penalty).
- Empirical simulation plots, heatmap figures (Section 2), and the rice GWAS dataset analysis
  (Section 4) are empirical rather than mathematical theorems and lie outside the formalization
  scope.
- Three source statement discrepancies in `JASA-v3.tex` (`arXiv:2408.07914v1`) are documented with
  formal Lean counterexamples and repaired formulations under `## Formalization Notes` below.

## Formalization Notes

All notes below refer to compiled source locations in
`JASA-v3.tex` (`arXiv:2408.07914v1`, 2024-08-14).

1. **Noise-predictor trace term in the Sequence I decomposition (Section 3.2, `JASA-v3.tex:526`)**:
   - In the unnumbered paragraph following Theorem 3.1 ((1)), for
     $d > \max(n_0, d_0)$, the printed formula writes the noise-predictor variance trace term as
     $\sigma^2 \operatorname{E}\operatorname{trace}\{\mathbf{Z}(\mathbf{X}\mathbf{X}^T + \mathbf{Z}\mathbf{Z}^T)^{-2}\}$.
     However, $\mathbf{Z} \in \mathbb{R}^{n_0 \times (d - d_0)}$ and
     $(\mathbf{X}\mathbf{X}^T + \mathbf{Z}\mathbf{Z}^T)^{-2} \in \mathbb{R}^{n_0 \times n_0}$
     are only conformable when $d - d_0 = n_0$, and even then the integrand is odd in $\mathbf{Z}$
     with expectation $0$ rather than the variance contribution
     $\sigma^2 \operatorname{E}\operatorname{trace}\{\mathbf{Z}\mathbf{Z}^T(\mathbf{X}\mathbf{X}^T + \mathbf{Z}\mathbf{Z}^T)^{-2}\} > 0$.
   - **Counterexample**: `Papers.arxiv_2408_07914.erratum1_printed_noise_trace_counterexample`
     (`Papers/arxiv-2408.07914/TestError.lean`) proves at $n_0 = 1$, $d_0 = 5$, $d = 6$,
     $\boldsymbol{\beta}_0 = \mathbf{0}$, $\sigma = 1$ that the printed integrand has expectation
     $0$, whereas `testErrorSeq1NoiseComp 1 5 6 0 1 > 0`.
   - **Repaired formulation**: `Papers.arxiv_2408_07914.testErrorSeq1_eq_signalComp_add_noiseComp`
     includes the missing $\mathbf{Z}^T$ factor in `testErrorSeq1NoiseComp`, yielding
     $R^{(d)} = R_{\mathrm{signal}}^{(d)} + R_{\mathrm{noise}}^{(d)}$.

2. **Boundedness of $\|\boldsymbol{\beta}_0\|$ when $d_0 / d \to \delta$ in Theorem 3.4 (Section 3.5, `JASA-v3.tex:661`)**:
   - In Theorem 3.4 (`JASA-v3.tex:656–663`), when $d_0(d) / d \to \delta \in [0, 1)$, the
     vector $\boldsymbol{\beta}_0 = \boldsymbol{\beta}_0^{(d)} \in \mathbb{R}^{d_0(d)}$ varies in
     dimension as $d \to \infty$ (whereas the prose implicitly treats $\boldsymbol{\beta}_0$ as
     fixed). Without assuming $\|\boldsymbol{\beta}_0^{(d)}\|$ stays bounded,
     $\|\hat{\boldsymbol{\beta}}_{-d_0}^{(d)}\| = O_p(d^{-1/2})$ fails.
   - **Counterexample**: `Papers.arxiv_2408_07914.erratum2_theorem_3_4_unbounded_beta0_counterexample`
     (`Papers/arxiv-2408.07914/RidgeApproximation.lean`) sets $n_0 = 1$, $d_0(d) = \lfloor d / 2 \rfloor$,
     $\sigma = 1$, and $\boldsymbol{\beta}_0^{(d)} = d^3 \mathbf{e}_0$, proving
     $\|\hat{\boldsymbol{\beta}}_{-d_0}^{(d)}\| \neq O_p(d^{-1/2})$.
   - **Repaired formulation**: `Papers.arxiv_2408_07914.theorem_3_4_seq1` assumes
     `(hβ : ∃ B : ℝ, ∀ᶠ d in atTop, ‖β₀ d‖ ≤ B)`, and `theorem_3_4_seq1_const_d0` specializes to
     constant $d_0, \boldsymbol{\beta}_0$.

3. **Non-degenerate penalty $\lambda \neq -1$ in Theorem 3.5 (Section 3.6, `JASA-v3.tex:683–688`)**:
   - In Theorem 3.5 (`JASA-v3.tex:683–688`), together with `JASA-v3.tex:662`
     ($\nu \in (0, 1)$, $n_0 = n\nu$), the conclusion
     $\|\hat{\boldsymbol{\beta}}_{(n), n\lambda} - \hat{\boldsymbol{\beta}}_{n(1-\nu+\lambda)}\| = O_p(n^{-1/2})$
     omits $\lambda \neq -1$: at $\lambda = -1$,
     $n^{-1}(\mathbf{X}^T\mathbf{X} + \mathbf{W}^T\mathbf{W}) + \lambda \mathbf{I}_{d_0}$ fluctuates
     at scale $n^{-1/2}$ around $0$, causing the resolvent to grow like $n^{1/2}$ rather than
     $O_p(n^{-1})$. Additionally, integer $n_0$ requires a sequence satisfying
     $n_0(n) - \nu n = O(\sqrt{n})$ (e.g., $n_0(n) = \lfloor \nu n \rfloor$).
   - **Counterexample**: `Papers.arxiv_2408_07914.erratum3_neg_ridge_lambda_neg_one_counterexample`
     (`Papers/arxiv-2408.07914/NegativeRidging.lean`) proves at $d_0 = 1$, $\nu = 1/2$,
     $n_0(n) = \lfloor n / 2 \rfloor$, $\lambda = -1$, $\boldsymbol{\beta}_0 = 1$, $\sigma = 1$ via
     the Berry–Esseen bound along $n = 2m$ that the difference is not $O_p(n^{-1/2})$.
   - **Repaired formulation**: `Papers.arxiv_2408_07914.theorem_3_5_negative_ridge` (for any
     $n_0(n) - \nu n = O(\sqrt{n})$ with $\nu \in (0, 1)$) and
     `Papers.arxiv_2408_07914.theorem_3_5_negative_ridge_floor` (for $n_0(n) = \lfloor \nu n \rfloor$)
     explicitly include `lam ≠ -1`.

## Module Map

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv-2408.07914.lean` | — | Umbrella export of all 12 formalization modules |
| `Papers/arxiv-2408.07914/Estimators.lean` | Sections 1.1, 3.1, 3.2, 3.5, 3.6 | `responseVec`, `designSeq1`, `estimatorSeq1`, `designSeq2`, `schurA11`, `schurA21`, `estimatorSeq2`, `ridgeEstimator`, `ridgeEstimatorSeq2`, `resolventDiffSeq1`, `resolventDiffSeq2`, `resolventDiffNegRidge` |
| `Papers/arxiv-2408.07914/GaussianModel.lean` | Sections 1.1, 3.1–3.6 | `noiseVecMeasure`, `trainMeasureSeq1`, `trainMeasureSeq2`, `testMeasureSeq1`, `testMeasureSeq2`, `condTestErrorSeq1`, `condTestErrorSeq2`, `testErrorSeq1`, `testErrorSeq2`, `ridgeTestError`, `seq1StreamMeasure`, `seq2StreamMeasure`, `isBigOInProbabilityAt_norm_iff` |
| `Papers/arxiv-2408.07914/Shrinkage.lean` | Sections 3.1, 3.5 | `ae_tendsto_smul_gram_infinitePi`, `ae_tendsto_gram_seq1`, `ae_shrinkage_estimatorSeq1`, `ae_tendsto_gram_seq2`, `ae_shrinkage_estimatorSeq2`, `ae_tendsto_estimatorSeq1Signal_kobak`, `ae_tendsto_estimatorSeq2_kobak` |
| `Papers/arxiv-2408.07914/TestError.lean` | Sections 3.2, 3.3 | `testErrorSeq1_zero`, `testErrorSeq1_of_le`, `testErrorENNRealSeq1_eq_top`, `testErrorSeq1_of_ge`, `isBigO_testErrorSeq1_sub`, `tendsto_testErrorSeq1_atTop`, `testErrorSeq1_eq_signalComp_add_noiseComp`, `erratum1_printed_noise_trace_counterexample` |
| `Papers/arxiv-2408.07914/TestErrorSeq2.lean` | Section 3.2 | `testErrorSeq2_zero`, `testErrorSeq2_of_le_n0_of_le`, `testErrorSeq2_of_le_n0_of_ge`, `testErrorENNRealSeq2_eq_top_of_pos`, `testErrorENNRealSeq2_eq_top` |
| `Papers/arxiv-2408.07914/TestErrorSeq2Schur.lean` | Section 3.2 | `testErrorENNRealSeq2_eq_schur_of_ge_n0`, `integrable_schur_trace_of_ge_n0`, `integrable_schur_bias_of_ge_n0`, `testErrorSeq2_eq_schur_of_ge_n0` |
| `Papers/arxiv-2408.07914/TestErrorSeq2Asymptotics.lean` | Section 3.2 | `testErrorENNRealSeq2_eq_ols_of_gt`, `integrable_ols_trace_of_ge`, `integrable_ols_bias_of_ge`, `integrable_condTestErrorSeq2_of_ge_n0_of_ge`, `testErrorSeq2_eq_ols_of_ge`, `testErrorENNRealSeq2_of_ge_n0_of_ge` |
| `Papers/arxiv-2408.07914/TestErrorAsymptotics.lean` | Section 3.3 | `isBigO_testErrorSeq2_sub`, `tendsto_testErrorSeq2_atTop`, `testError_equal_endpoints_and_blowup` |
| `Papers/arxiv-2408.07914/Conditioning.lean` | Section 3.4 | `pinvL2CondNumber_transpose`, `pinvL2CondNumber_submatrix_cols_le`, `pinvL2CondNumber_submatrix_rows_le`, `isGreatest_pinvL2CondNumber_prefix_cols`, `isGreatest_pinvL2CondNumber_prefix_rows`, `ae_pinvL2CondNumber_prefix_cols_mono_stdGaussianMatrix` |
| `Papers/arxiv-2408.07914/StochasticOrder.lean` | Sections 3.5, 3.6 | `isUnit_det_and_opNorm_inv_le_of_posSemidef_add_smul_add`, `measureReal_opNorm_centered_rowGram_ge_le`, `measureReal_opNorm_centered_colGram_ge_le`, `isBigOInProb_*` combinators for `ProbabilityTheory.IsBigOInProbabilityAt` |
| `Papers/arxiv-2408.07914/RidgeApproximation.lean` | Section 3.5 | `theorem_3_4_seq1`, `theorem_3_4_seq1_const_d0`, `theorem_3_4_seq2`, `theorem_3_4_seq2_const_n0`, `kobak_seq1_normalized`, `kobak_seq2_neg_ridge_normalized`, `kobak_seq2_normalized`, `erratum2_theorem_3_4_unbounded_beta0_counterexample` |
| `Papers/arxiv-2408.07914/NegativeRidging.lean` | Section 3.6 | `theorem_3_5_negative_ridge`, `theorem_3_5_negative_ridge_floor`, `nakkiranOptimalRidge`, `isMinOn_ridgeTestError_Ioi`, `ridgeTestError_nakkiranOptimalRidge_lt`, `optimalRidgePenaltySeq2`, `optimalRidgePenaltyKobak`, `erratum3_neg_ridge_lambda_neg_one_counterexample`, `negative_ridging_joint_witness` |
