# Over-the-Air Federated Learning via Weighted Aggregation (`arXiv:2409.07822v1`)

Lean 4 formalization of the analytical model, equalization MSE, convergence analysis, and
aggregation weight optimization in *Over-the-Air Federated Learning via Weighted Aggregation*
(`arXiv:2409.07822v1`), all enclosed within `namespace Papers.arxiv_2409_07822`.

## Source & Attribution

- **Title**: *Over-the-Air Federated Learning via Weighted Aggregation*
- **Author(s)**: Seyed Mohammad Azimi-Abarghouyi, Leandros Tassiulas
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2409.07822 (`arXiv:2409.07822v1`); arXiv cs.IT (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are
  an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Prerequisites

- **Mathematical scope**: Covers all definitions, assumptions, lemmas, theorems, corollaries,
  analytical remarks, and optimization algorithms in Sections II–V and Appendix A of
  `arXiv_WAFeL.tex` (`arXiv:2409.07822v1`), using only standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.
  - Figures 1 and 2 (`CFFL.pdf` and `receiver.jpg`) are incorporated into the system model
    (first-quadrant partial phase compensation $[0, \pi/2)$ and the server linear equalizer
    receiver architecture).
  - Section VI (Table 1 and Figures 3–9) reports empirical MNIST/CIFAR-10 neural-network
    experiments rather than mathematical theorems and is outside the mathematical scope.
  - Several statements and proof steps in the source preprint require repaired hypotheses or exact
    formulations; each discrepancy is demonstrated with a compiling genuine-carrier counterexample
    in `ErrataCounterexamples.lean` and detailed in `## Formalization Notes` below.
- **Canonical carriers & shared prerequisites**: Model vectors use `EuclideanSpace ℝ (Fin s)`,
  channels and matrices use `Matrix (Fin 2) (Fin K) ℝ` and `Matrix (Fin K) (Fin K) ℝ`
  (`Matrix.PosDef`, `Matrix.PosSemidef`), probability uses `Measure`, `IsProbabilityMeasure`,
  `Filtration`, `MemLp`, and `Integrable`, and proofs reuse:
  - `PaperLib.LinearAlgebra.Matrix.Woodbury`
    (`Matrix.PosDef.woodbury_inv_add_div_smul_conjTranspose_mul_self`)
  - `PaperLib.Optimization.FirstOrder.Smoothness` (`TauCeti.HasLipschitzGrad`)
  - `PaperLib.Probability.StochasticApproximation.MartingaleDifference`
    (`MeasureTheory.IsMartingaleDifference`)

## Formalization Notes

During formalization of `arXiv:2409.07822v1`, eight local mathematical discrepancies were
identified. Each is accompanied by a compiling genuine-carrier counterexample in
[ErrataCounterexamples.lean](Papers/arxiv_2409_07822/ErrataCounterexamples.lean) under all standing assumptions of the
paper, together with the repaired theorem proved under standard Lean axioms:

1. **MMSE equalizer shrinkage bias and missing conditional orthogonality in Theorem 2** (Section
   III.B, eq. (14) and surrounding discussion; Theorem 2, eqs. (26)–(27); Appendix A, expectation
   step of the proof of Theorem 2—note also that Appendix A's section header is titled "Proof of
   Theorem 1" while proving Theorem 2). Section III.B states that adding
   $\sum_{k=1}^K \alpha_k \mu_k \mathbf{1}^\top$ to
   $\frac{1}{\sqrt{P}}\mathbf{b}^\top \mathbf{Y}$ yields an unbiased estimate of
   $\sum_{k=1}^K \alpha_k \mathbf{w}_k^\top$, and the one-round expectation expansion in Appendix A
   drops $\mathbb{E}\{\nabla F(\mathbf{w}_{\mathrm{G},t})^\top \boldsymbol\epsilon(\boldsymbol\alpha_t)\}$.
   At finite $\mathrm{SNR}$, Theorem 1's MMSE equalizer $\mathbf{b}_{\mathrm{opt}}$ shrinks the
   normalized signal ($\mathbf{b}_{\mathrm{opt}}^\top \mathbf{H} \neq (\boldsymbol\alpha \odot
   \boldsymbol\sigma)^\top$), creating persistent bias whenever local models correlate with
   $\nabla F(\mathbf{w}_{\mathrm{G},t})$.
   - *Counterexample*: `Papers.arxiv_2409_07822.erratum_mmse_shrinkage_biased_and_theorem2_false`
     constructs a 5-round trajectory ($K = 1, s = 2, h_1 = \frac{1}{4}+\frac{i}{4}, \mathrm{SNR}=1,
     \eta=\frac{1}{2}, \tau=1$) running `optEqualizer` and `serverEstimate` with i.i.d. AWGN,
     exhibiting persistent shrinkage bias $-\frac{16}{17} \neq 0$, exact roundwise
     $\mathrm{MSE}_t = \mathbb{E}\{\mathrm{optMSE}_t\}$, and a violation of Theorem 2's literal
     bound without `herr_orth` (the rearranged 5-round lower bound satisfies
     $\sum_{t=0}^4 (\mathbb{E}\|\nabla F(\mathbf{w}_{\mathrm{G},t})\|^2 - 2\,\mathrm{MSE}_t)
     \ge \frac{2360}{153} > \frac{4096}{289} = 4 F(\mathbf{w}_{\mathrm{G},0})$).
   - *Formalization*: `Papers.arxiv_2409_07822.serverEstimate_error_integral_eq_zero` proves
     unbiasedness when normalized vectors and noise have zero mean; `convergenceRate_tau_one` and
     `convergenceRate_repaired` explicitly assume roundwise orthogonality `herr_orth`, justified from
     conditional zero expectation by `integral_inner_eq_zero_of_condIndepFun` and
     `integral_inner_grad_sub_smul_err_eq_zero`.

2. **Unconditional zero-mean error does not imply orthogonality with the gradient** (Appendix A,
   expectation step of the proof of Theorem 2). Even when
   $\mathbb{E}\{\boldsymbol\epsilon(\boldsymbol\alpha_t)\} = \mathbf{0}$ unconditionally,
   correlation between $\boldsymbol\epsilon(\boldsymbol\alpha_t)$ and
   $\nabla F(\mathbf{w}_{\mathrm{G},t})$ can keep
   $\mathbb{E}\{\nabla F(\mathbf{w}_{\mathrm{G},t})^\top \boldsymbol\epsilon(\boldsymbol\alpha_t)\}
   > 0$.
   - *Counterexample*: `Papers.arxiv_2409_07822.erratum_theorem2_zeroMean_err_counterexample`
     exhibits a fair-coin space at $\tau = 1$ with $\mathbb{E}\{\boldsymbol\epsilon_t\} = \mathbf{0}$
     where Theorem 2's bound evaluates to $\frac{9}{10} < 1$.
   - *Formalization*: `oneRound_descent_with_bias` retains the exact inner-product bias term, while
     `convergenceRate_tau_one` and `convergenceRate_repaired` assume `herr_orth`.

3. **Multi-step variance-splitting identities for $\tau \ge 2$** (Appendix A, multi-step
   variance-splitting identities for the local and weighted gradient norms in the proof of
   Theorem 2). For $\tau \ge 2$, the later deterministic gradient $\nabla F(\mathbf{w}_{k,t,1})$
   depends on earlier noise $\boldsymbol\delta_{k,0}$, so the cross-expectation
   $\mathbb{E}\{\langle \nabla F(\mathbf{w}_{k,t,1}), \boldsymbol\delta_{k,0}\rangle\}$ need not
   vanish, refuting both equality and `≤` in Appendix A's variance-splitting steps. Consequently,
   the step-size bound $1 - \frac{L^2\eta^2}{2}\tau(\tau-1) - L\eta\tau \ge 0$ is weaker than
   Young/Cauchy–Schwarz splitting requires for $\tau \ge 2$.
   - *Counterexample*: `Papers.arxiv_2409_07822.erratum_appendixA_variance_split_905_945_false`
     exhibits a 4-point martingale-difference filtration with $K = 1, B_1 = 1, \tau = 2, L = 1,
     \eta = \frac{1}{5}$ where equality fails on $F_1(w) = \frac{1}{2}w^2$ ($\frac{41}{25} \neq
     \frac{51}{25}$) and LHS strictly exceeds RHS on a $1$-smooth bounded-below $F_2 \ge -1$
     ($\frac{61}{25} > \frac{51}{25}$).
   - *Formalization*: `convergenceRate_tau_one` and `fedAvg_convergenceRate_tau_one` prove the exact
     source rate at $\tau = 1$; `convergenceRate_repaired` and `fedAvg_convergenceRate_repaired`
     prove the general-$\tau$ rate via $2\|\cdot\|^2$ Young splitting (`wafelRepairedErrorTerm` and
     `idealRepairedErrorTerm` under $1 - L^2\eta^2\tau(\tau-1) - 2L\eta\tau \ge 0$).

4. **Scaling factor of the quadratic mismatch term in Remark 5** (Section IV, Remark 5). Remark 5
   states a scaling factor of $\eta^2 \frac{\sigma_\mathrm{g}^2}{B}\tau$, whereas eqs. (27) and
   (29) yield $\eta^2 \sigma_\mathrm{g}^2 \tau$ (since $\frac{1}{B} = \mathbf{b}_\mathrm{w}^\top
   \mathrm{diag}\{\mathbf{b}_\mathrm{s}\}\mathbf{b}_\mathrm{w}$ already carries the factor
   $\frac{1}{B}$).
   - *Counterexample & formalization*:
     `Papers.arxiv_2409_07822.erratum_remark5_scaling_factor_false` ($B = [2], \eta = \sigma_g =
     \tau = 1$) and `wafelErrorTerm_sub_idealErrorTerm`.

5. **Minimizer of the zero-MSE error term when $\tau \ge 2$ and batch sizes differ** (Section IV,
   Remark 9). When $\tau \ge 2$ and $B_k$ are not all equal, the linear term
   $\frac{L\eta^3\tau(\tau-1)}{2}\sigma_\mathrm{g}^2 \boldsymbol\alpha_t^\top \mathbf{b}_\mathrm{s}$
   gives nonzero directional derivative along $\mathbf{1}^\top \mathbf{v} = 0$ at
   $\mathbf{b}_\mathrm{w}$.
   - *Counterexample & formalization*:
     `Papers.arxiv_2409_07822.erratum_remark9_zero_mse_minimizer_false` ($B = [1, 3], \tau = 2,
     \eta = \frac{1}{8}$) shows $\boldsymbol\alpha = [\frac{15}{64}, \frac{49}{64}]$ beats
     `batchWeightVec B`; `batchWeightVec_minimizes_error_of_tau_one` and
     `batchWeightVec_minimizes_error_of_equal_batch` prove optimality of `batchWeightVec B` when
     $\tau = 1$ or all $B_k$ are equal.

6. **Positivity and sign claims in the proof of Theorem 3** (Section V, proof of Theorem 3,
   following eq. (38)). Under strictly first-quadrant channels, `mseMatrix` (and `costMatrix`) can
   have negative off-diagonal entries, positive-definite entrywise-positive matrices can have
   negative entries in $M^{-1}$ and $N^{-1}\mathbf{1}$, and `optimalAlpha G c` can have negative
   entries at both $\tau = 1$ and $\tau = 2$.
   - *Counterexample & formalization*: `Papers.arxiv_2409_07822.erratum_theorem3_sign_claims_false`
     refutes all three sign claims; `optimalAlpha_isMin` and `optimalAlpha_unique` formalize
     Theorem 3 as the unique global minimizer on the affine hyperplane $\sum_k \alpha_k = 1$.

7. **Singular-value RHS in eq. (40) and Remark 10** (Section V, eq. (40) and Remark 10). The second
   equality in eq. (40) holds when $\mathbf{H}_t^\top \mathbf{H}_t$ is diagonal, and increasing the
   singular values of $\mathbf{H}_t$ alone need not decrease $\mathcal{I}_t(\boldsymbol\alpha_t)$
   unless $\mathbf{H}_2^\top\mathbf{H}_2 \succeq \mathbf{H}_1^\top\mathbf{H}_1$.
   - *Counterexample & formalization*:
     `Papers.arxiv_2409_07822.erratum_eq558_rhs_and_remark10_false` gives strictly first-quadrant
     counterexamples to both claims; `optimalCost_tau_one_diagonal`, `optimalCost_antitone_loewner`,
     and `optimalCost_antitone_smul_channel` prove the sharp diagonal and Loewner-monotone theorems.

8. **Omitted $-\lambda\,\mathrm{th}_i$ threshold term in Lagrangian duals** (Sections V.A–V.B,
   eqs. (42), (43), (47), and (48)). Omitting $-\lambda\,\mathrm{th}_i$ breaks weak duality and
   alters $\frac{d}{d\lambda}g_i(\lambda)$ relative to the subgradient expression in Section V.A
   and Algorithms 1–2.
   - *Counterexample & formalization*: `Papers.arxiv_2409_07822.erratum_omitted_dual_threshold_term`
     exhibits primal-feasible $\boldsymbol\alpha = [\frac{1}{2}, \frac{1}{2}]$ violating weak duality
     without $-\lambda\,\mathrm{th}_i$; `alg1DualObj`, `alg2DualObj`, `alg1_weak_duality`,
     `alg2_weak_duality`, `alg1DualObj_hasDerivAt`, `alg2DualObj_hasDerivAt`,
     `alg1_kkt_sufficient`, `alg2_kkt_sufficient`, `alg1Step_approx_suboptimal`, and
     `alg2Step_approx_suboptimal` formalize the exact Lagrangian duals and Algorithms 1–2.

## Module Map

- [Papers/arxiv_2409_07822.lean](Papers/arxiv_2409_07822/) — top-level module re-exporting all
  five submodules.
- [Defs.lean](Papers/arxiv_2409_07822/Defs.lean) — empirical local/global loss (`localLoss`, `globalLoss`), transmit
  normalization (`sampleMean`, `sampleVar`, `sampleStd`, `normalizeVec`), complex-to-real MAC
  representation (`channelMatrix`, `rxComplexSignal`, `rxRealMat`, `serverEstimate`), MSE/cost forms
  (`mseQuadForm`, `mseMatrix`, `optEqualizer`, `optMSE`, `costMatrix`, `costLinear`),
  batch-heterogeneity weights (`invBatchVec`, `totalBatch`, `batchWeightVec`), and error terms
  (`wafelErrorTerm`, `wafelRepairedErrorTerm`, `idealErrorTerm`, `idealRepairedErrorTerm`).
- [EqualizationMSE.lean](Papers/arxiv_2409_07822/EqualizationMSE.lean) — measurability of normalization maps, unbiasedness
  identity (`serverEstimate_error_integral_eq_zero`), MSE expectation derivations
  (`mse_eq_mseQuadForm`, `mse_eq_mseQuadForm_of_jointIndep`, `mse_eq_mseQuadForm_of_localModels`),
  Theorem 1 MMSE equalizer (`optEqualizer_isMin`, `optEqualizer_unique`), Woodbury identity
  (`woodbury_channelMatrix_inv`, `mseQuadForm_optEqualizer_eq_optMSE`), positive definiteness of
  `mseMatrix`, and a `16`-point joint witness (`witness_mse_eq_optMSE`).
- [Convergence.lean](Papers/arxiv_2409_07822/Convergence.lean) — local SGD recursion (`localUpdate`,
  `weighted_localUpdate_sub`), conditional-independence orthogonality criteria
  (`integral_inner_eq_zero_of_condIndepFun`, `integral_inner_grad_sub_smul_err_eq_zero`), biased
  one-round descent (`oneRound_descent_with_bias`), exact `τ = 1` Theorem 2 and Corollary 1
  (`convergenceRate_tau_one`, `fedAvg_convergenceRate_tau_one`), repaired general-`τ` bounds
  (`convergenceRate_repaired`, `fedAvg_convergenceRate_repaired`), Remarks 2/3/6/7/8/9
  (`wafelErrorTerm_mono`, `wafelErrorTerm_mismatch_scaling_ratio`,
  `wafelErrorTerm_sub_idealErrorTerm`, `mismatch_equal_batch`, `wafelErrorTerm_tau_one`,
  `batchWeightVec_minimizes_error_of_tau_one`, `batchWeightVec_minimizes_error_of_equal_batch`), and
  joint witness (`exists_joint_convergenceRate_witness`).
- [WeightOptimization.lean](Papers/arxiv_2409_07822/WeightOptimization.lean) — positivity of `costMatrix`, `alg1Matrix`, and
  `alg2Matrix`, Theorem 3 KKT optimality and uniqueness on $\mathbf{1}^\top \boldsymbol\alpha = 1$
  (`optimalAlpha`, `optimalAlpha_kkt`, `optimalAlpha_isMin`, `optimalAlpha_unique`,
  `optimalCost_eq`, `optimalCost_wafelErrorTerm_eq`), exact `τ = 1` and diagonal-channel formulas
  (`optimalCost_tau_one`, `optimalCost_tau_one_diagonal`), Loewner monotonicity repair of Remark 10
  (`optimalCost_antitone_loewner`, `optimalCost_antitone_smul_channel`), repaired Lagrangian duals
  (`alg1DualObj`, `alg2DualObj`), weak duality, KKT sufficiency, exact derivatives
  (`alg1DualObj_hasDerivAt`, `alg2DualObj_hasDerivAt`), Algorithms 1 and 2 initializations,
  suboptimality bounds, and steps (`alg1_init_eq`, `alg2_init_eq`, `alg1Step`, `alg2Step`,
  `alg1Step_kkt_sufficient`, `alg2Step_kkt_sufficient`, `alg1Step_approx_suboptimal`,
  `alg2Step_approx_suboptimal`), and joint witness (`exists_weightOptimization_joint_witness`).
- [ErrataCounterexamples.lean](Papers/arxiv_2409_07822/ErrataCounterexamples.lean) — genuine-carrier counterexamples for
  every source discrepancy in `arXiv:2409.07822v1`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2409_07822
```
