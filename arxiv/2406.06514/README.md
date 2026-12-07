# Random Features Approximation for Control-Affine Systems (`arXiv:2406.06514v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms of the mathematical definitions,
theorems, propositions, lemmas, and appendix derivations in:

- **Paper**: *Random Features Approximation for Control-Affine Systems*
- **Authors**: Kimia Kazemian, Yahya Sattar, Sarah Dean
- **Identifier**: `arXiv:2406.06514v2` (`cs.LG`, `cs.SY`, `eess.SY`, `math.OC`, `stat.ML`)
- **Compiled source**: `root.tex`

## Source & Attribution

- **Title**: *Random Features Approximation for Control-Affine Systems*
- **Author(s)**: Kimia Kazemian, Yahya Sattar, Sarah Dean
- **Copyright**: Copyright © 2024 Kimia Kazemian, Yahya Sattar, Sarah Dean (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06514 (`arXiv:2406.06514v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Shared Library Prerequisites (`PaperLib`)

- `PaperLib/Analysis/Fourier/RandomFourier.lean`:
  Universe-polymorphic basepoint-centered Hilbert feature maps (`basepointCenteredFeature`),
  positive semidefiniteness of $k(x, y) - k(x, x_0)k(y, x_0)$, trigonometric random Fourier feature
  maps (`randomFourierFeature`), Bochner spectral measures (`bochnerSpectralMeasure`), Gaussian
  spectral measures (`gaussianSpectralMeasure`), and unbiasedness of random Fourier features for
  single and separable product shift-invariant kernels.
- Canonical carriers reused from `PaperLib`:
  `PaperLib.Analysis.PositiveDefinite.Aronszajn` (`RKHS`),
  `PaperLib.Statistics.GaussianProcess.Defs` (`kernelGram`, `kernelVec`, `regKernelGram`,
  `gpRegMean`, `gpRegVar`, `gpRegStd`, `rbfKernel`),
  `PaperLib.Statistics.Bayesian.KernelBanditPosterior` (`ProbabilityTheory.kernelSampleGram`,
  `ProbabilityTheory.kernelCrossVec`, `ProbabilityTheory.kernelRidgeMean`,
  `ProbabilityTheory.kernelRidgeVar`, `ProbabilityTheory.kernelRidgeStd`,
  `ProbabilityTheory.kernelInfoGain`, `ProbabilityTheory.maxKernelInfoGain`),
  `PaperLib.Optimization.Conic.SecondOrderCone` (`ProperCone.secondOrderCone`), and
  `PaperLib.Optimization.NonlinearProgramming.QuadraticProgram` (`Optimization.qpObj`,
  `Optimization.IsQPFeasible`, `Optimization.IsQPPrimalOpt`).

### Paper Formalization (`Papers/arxiv_2406_06514/`)

All declarations are scoped inside `namespace Papers.arxiv_2406_06514` and re-exported by
`Papers/arxiv_2406_06514.lean`:

1. `Papers/arxiv_2406_06514/Defs.lean`:
   Core definitions and `@[simp]`/`@[ext]` APIs for control-affine functions (`IsAffineInControl`),
   continuous/discrete control-affine dynamics (`ControlAffineDynamics`), ridge regression loss
   (`ridgeLoss`), Affine Dot Product (`adpBasis`, `adpKernel`) and Affine Dense (`adBasis`,
   `adKernel`) compound bases and kernels, GP and RF posterior means/variances/standard
   deviations, `CCF-QP` / `CE-CCF-QP` / `BLR-CCF-SOCP` / `RF-CCF-SOCP` feasible sets, and the
   two-link actuated double pendulum model (`DoublePendulum`).
2. `Papers/arxiv_2406_06514/ControlAffineModels.lean`:
   Section 2 control-affineness of discrete dynamics, continuous time derivatives, forward Euler
   finite differences, certificate chain rule and exact linear-certificate divided-difference
   Lie-derivative identity, residual certificate derivatives and finite differences, linear/kernel
   span models, and synthetic control-affine benchmark (Definition 1, Examples 1–4, Eq. (13));
   ridge regression normal equations (`reg ≥ 0`) and unique minimizer (`reg > 0`, Eqs. (2)–(3));
   Woodbury kernel-trick equivalence between RF and GP posteriors; and scalar RKHS feature
   characterization (Lemma 1).
3. `Papers/arxiv_2406_06514/CompoundKernels.lean`:
   Section 2.2 and Section 3.2 random Fourier feature representations, Gaussian bandwidth
   counterexample and repair for Example 5, basepoint-centered shift-invariant RKHS lemma, positive
   semidefiniteness and RKHS existence for ADP and AD kernels (Theorem 2), unbiasedness of ADP-RF
   (Theorem 1) and AD-RF (Theorem 3) for general, Bochner-spectral, and Gaussian measures, and
   sharp pointwise compound kernel approximation bounds repairing Proposition 1 (Eq. (6)).
4. `Papers/arxiv_2406_06514/CertificateControl.lean`:
   Section 4, Appendix D, and Appendices E.3–E.4 convexity, closedness, and unique minimum-norm
   optimality for `CCF-QP`, `CE-CCF-QP`, residual `CE-CCF-QP`, slack-relaxed `CCF-QP`,
   `BLR-CCF-SOCP`, and `RF-CCF-SOCP`, canonical bridges to
   `ProperCone.secondOrderCone` and `Optimization.IsQPPrimalOpt`
   (`mem_blrCcfSocpFeasible_iff_mem_secondOrderCone`, `ccfQpObjective_eq_qpObj_add`,
   `mem_ccfQpFeasible_iff_isQPFeasible`, `isMinOn_ccfQpObjective_iff_isQPPrimalOpt`,
   `existsUnique_isQPPrimalOpt_ccfQp`), soundness of the robust SOCP constraints for `CCF-QP`
   feasibility, and closed-loop exponential CLF decay and CBF safety guarantees.
5. `Papers/arxiv_2406_06514/DoublePendulum.lean`:
   Appendix E.1 Euler–Lagrange equations derived from kinetic and potential energies (Eqs. (15)–(18)),
   equivalence to the manipulator equation (Eqs. (19)–(23)) and 4-state/2-input control-affine
   dynamics (Eq. (24)), $2 \times 2$ actuation matrix repair, nominal inverse-dynamics
   feedback linearization controller, slack-relaxed QP controller uniqueness, quadratic CLF
   positive definiteness and gradient, and non-degenerate domain inhabitation.
6. `Papers/arxiv_2406_06514/PosteriorAnalysis.lean`:
   Appendix B.1–B.2 variational characterization and nonnegativity of GP/RF posterior variance,
   sample-addition variance monotonicity, BLR-to-GP posterior equivalence (Eq. (7)), noiseless
   posterior mean consistency, non-affineness of the Vanilla-K RBF kernel (Section 3.3), canonical
   `PaperLib.Statistics.GaussianProcess` bridges, and regularization scaling counterexamples.
7. `Papers/arxiv_2406_06514/AffinePosteriors.lean`:
   Appendix B.2 and Appendix D affine posterior mean and quadratic variance / Euclidean norm
   factorizations (`Ω_ADK`, `Ω_ADPK`, `Ω_ADPRF`, `Ω_ADRF`), control-affineness of posterior means,
   and unique minimum-norm SOCP solvability for AD-K, ADP-K, ADP-RF, and AD-RF.
8. `Papers/arxiv_2406_06514/SubgaussianQuadForm.lean`:
   Subgaussian quadratic-form concentration (`quadForm_measureReal_gt_le_of_hasSubgaussianMGF`) and
   subgaussian linear-combination tail bounds (`hasSubgaussianMGF_inner_of_iIndepFun`) for
   independent bounded zero-mean noise vectors via spectral-norm and Frobenius trace eigenvalue
   identities (`hermitian_norm_eigenvalues_eq_l2_opNorm`,
   `hermitian_sum_sq_eigenvalues_eq_trace_sq`).
9. `Papers/arxiv_2406_06514/ConfidenceBounds.lean`:
   Appendix B.1 mutual information gain `infoGain` and `maxInfoGain`, rank-one determinant update,
   monotonicity, dependent-noise counterexamples to Theorem 4, and self-contained frequentist RKHS
   confidence bounds (`abs_gpPosteriorMean_sub_inner_le_srinivas`,
   `abs_gpPosteriorMean_sub_inner_le_srinivas_rkhs`, and
   `abs_gpPosteriorMean_sub_inner_le_srinivas_anytime`) with joint witnesses
   (`srinivas_rkhs_joint_witness`, `srinivas_anytime_joint_witness`).
10. `Papers/arxiv_2406_06514/PerturbationBounds.lean`:
    Appendix B.3 resolvent, Gram-matrix, and evaluation-vector perturbation bounds, Frobenius vs.
    spectral norm and variance-to-std counterexamples, and GP/RF posterior mean and variance
    perturbation bounds.
11. `Papers/arxiv_2406_06514/KernelRKHSBridges.lean`:
    Appendix B.3 (`root.tex:856`) componentwise-to-compound RKHS realization for ADP kernels
    (`exists_rkhs_mem_adpKernel_of_components`) and exact origin-matching characterization and
    counterexample for AD kernels (`exists_rkhs_mem_adKernel_of_centered`, `adCompound_rkhs_iff`,
    `erratum_prop2_ad_componentwise_rkhs_counterexample`).
12. `Papers/arxiv_2406_06514/SafetyBounds.lean`:
    Assembled Proposition 2 bounds with explicit polynomial `(ν, ι, Δ)` and unconditional affine
    parameters (`prop2PolyNu`, `prop2PolyIota`, `prop2PolyDelta`, `prop2UncondCVar`, `prop2UncondNu`,
    `prop2UncondDelta`, `prop2Beta`, `prop2DataBound`), paper-parameterized bounds
    (`abs_target_sub_rfPosteriorMean_le_prop2_paperParams`), and end-to-end probabilistic
    `RF-CCF-SOCP` safety theorems (`rfCcfSocp_probabilistic_safety`,
    `rfCcfSocp_probabilistic_safety_srinivas`, `rfCcfSocp_probabilistic_safety_poly`,
    `rfCcfSocp_probabilistic_safety_uncond_poly`,
    `rfCcfSocp_probabilistic_safety_srinivas_uncond_poly`,
    `rfCcfSocp_probabilistic_safety_union_bound`, `prop2_joint_domain_inhabited`,
    `rfCcfSocp_probabilistic_safety_joint_witness`, and
    `rfCcfSocp_probabilistic_safety_union_bound_witness`, with Srinivas bounds holding uniformly
    across all `N ≥ 0` and `δ ∈ (0, 1]`).
13. `Papers/arxiv_2406_06514/CompoundSafetyBounds.lean`:
    End-to-end componentwise-to-compound ADP and AD `RF-CCF-SOCP` probabilistic safety theorems for
    both deterministic (`rfCcfSocp_probabilistic_safety_adp_uncond_poly`,
    `rfCcfSocp_probabilistic_safety_ad_uncond_poly`) and random-feature union bounds without
    global `κ_diag` assumptions on unbounded inputs (`rfCcfSocp_probabilistic_safety_adp_union_bound`,
    `rfCcfSocp_probabilistic_safety_ad_union_bound`), with unconditional non-degenerate joint
    witnesses (`rfCcfSocp_probabilistic_safety_adp_witness`,
    `rfCcfSocp_probabilistic_safety_ad_witness`).

## Formalization Notes

The following mathematical discrepancies appear in the compiled LaTeX source
(`root.tex`, `arXiv:2406.06514v2`) and are documented alongside
machine-checked counterexamples and corrected statements in `Papers/arxiv_2406_06514/`:

1. **Gaussian Spectral Variance Scaling in Example 5 (, Section 2.2, `root.tex:345–346`)**:
   - **Source statement**: Draws random Fourier frequencies $\vartheta \sim \mathcal{N}(0, 2\gamma I_d)$ and claims the resulting random Fourier basis approximates the RBF kernel $k(s, s') = \exp(-\|s - s'\|_2^2 / \gamma)$.
   - **Analysis**: The characteristic function of $\mathcal{N}(0, 2\gamma I_d)$ evaluated at $s - s'$ yields $\mathbb{E}[\cos(\vartheta^\top(s - s'))] = \exp(-\gamma \|s - s'\|_2^2)$, which matches $\exp(-\|s - s'\|_2^2 / \gamma)$ only when $\gamma = 1$ (for $\gamma = 2$ and $\|s - s'\|_2 = 1$, $\exp(-2) \neq \exp(-1/2)$).
   - **Formalization & repair**: Counterexample proved in `Papers.arxiv_2406_06514.erratum_ex_rff_gaussian_variance_counterexample` (`Papers/arxiv_2406_06514/CompoundKernels.lean`); corrected bandwidth $\vartheta \sim \mathcal{N}(0, (2/\gamma) I_d)$ and kernel $k(s, s') = \exp(-\gamma \|s - s'\|_2^2)$ proved in `Papers.arxiv_2406_06514.ex_rff_repaired_bandwidth` and `Papers.arxiv_2406_06514.ex_rff_repaired_variance`.

2. **Pointwise Compound Kernel Approximation Bound in Proposition 1 (, Section 3.2, Eq. (6), `root.tex:491–497`)**:
   - **Source statement**: Assumes $|k_i(x)| \le 1$ and $|k_i(x) - \psi_i(x)^\top \psi_i(x)| \le \varepsilon$ for all $x \in \mathcal{X}$ and $i \in [m+1]$, and claims
     $$\max\bigl\{|k_c(s, s') - \varphi_c(s)^\top \varphi_c(s')|,\, |k_d(s, s') - \varphi_d(s)^\top \varphi_d(s')|\bigr\} \le \varepsilon(u^\top u' + 1).$$
   - **Analysis**:
     1. *Sign issue when $u^\top u' < -1$*: The right-hand side $\varepsilon(u^\top u' + 1)$ becomes negative whenever $u^\top u' < -1$ (for example, $m = 1$, $u = (1)$, $u' = (-2)$, $\varepsilon = 2$ gives $\varepsilon(u^\top u' + 1) = -2 < 0$, contradicting nonnegativity of the left-hand side; `Papers.arxiv_2406_06514.erratum_prop_kernelapprox_negative_dot_counterexample`).
     2. *Missing factor $(m+1)$ for the Affine Dense (AD) kernel*: Because $k_d$ sums $(m+1)^2$ bilinear terms $y_i(e_{ij} - \hat{e}_{ij})y'_j$, the AD error can reach $(m+1)\varepsilon(\|u\|_2^2 + 1) = 4\varepsilon > 2\varepsilon = \varepsilon(u^\top u' + 1)$ when $m = 1$, $u = u' = (1)$ (`Papers.arxiv_2406_06514.erratum_prop_kernelapprox_ad_missing_factor_counterexample`), and already yields error $1 > 7/8 = \varepsilon(u^\top u' + 1)$ for small $\varepsilon = 7/16 < 1/2$ and $u = u' = (1)$ on compact domains (`Papers.arxiv_2406_06514.erratum_prop_kernelapprox_small_eps_counterexample`).
     3. *Diagonal-only hypothesis*: Assuming $|k_i(x) - \psi_i(x)^\top \psi_i(x)| \le \varepsilon$ only at $x = x'$ and $i = j$ does not constrain two-point inner products $\psi_i(x)^\top \psi_i(x')$ for $x \neq x'$ or cross inner products $\psi_i(x)^\top \psi_j(x')$ for $i \neq j$ (`Papers.arxiv_2406_06514.erratum_prop_kernelapprox_diagonal_only_counterexample`, `Papers.arxiv_2406_06514.erratum_prop_kernelapprox_diagonal_rff_counterexample`).
   - **Formalization & repair**: Counterexamples proved in `Papers/arxiv_2406_06514/CompoundKernels.lean`; sharp bounds $\varepsilon\sqrt{\|u\|_2^2 + 1}\sqrt{\|u'\|_2^2 + 1}$ for ADP and $\varepsilon(m+1)\sqrt{\|u\|_2^2 + 1}\sqrt{\|u'\|_2^2 + 1}$ for AD proved in `Papers.arxiv_2406_06514.adpKernel_sub_inner_adpBasis_le` and `Papers.arxiv_2406_06514.adKernel_sub_inner_adBasis_le`.

3. **Omitted Sample-Independence Hypothesis in Theorem 4 (, Appendix B.1, `root.tex:784–790`)**:
   - **Source statement**: Assumes only that the noise sequence $\{\epsilon_i\}_{i=1}^\infty$ is zero mean and uniformly bounded by $\sigma_N$, omitting sample-independence (or martingale-difference adaptation).
   - **Analysis**: Without independence across samples, taking $\epsilon_i \equiv R$ for a single Rademacher variable $R \in \{-1, +1\}$ satisfies $\mathbb{E}[\epsilon_i] = 0$ and $|\epsilon_i| \le 1$, yet causes $|\mu(s_*) - h(s_*)|$ to exceed the claimed confidence bound with probability $1$ for large $N$ ($N = 100{,}000$, $\delta = 1/2$, $k \equiv 1$, $\lambda_N = 1$, both for $h \equiv 0$ and for $h \equiv 1$ with $\|h\|_k = B = 1$).
   - **Formalization & repair**: Counterexamples proved in `Papers.arxiv_2406_06514.erratum_gptheorem_dependent_noise_counterexample` and `Papers.arxiv_2406_06514.erratum_gptheorem_dependent_noise_nonzero_rkhs_counterexample` (`Papers/arxiv_2406_06514/ConfidenceBounds.lean`); repaired uniform-in-$s_*$ and anytime frequentist confidence bounds for all $\delta \in (0, 1]$ and $N \ge 0$ under sample-independence and $\sigma_N^2 \le \lambda_N$ proved in `Papers.arxiv_2406_06514.abs_gpPosteriorMean_sub_inner_le_of_iIndep_bounded`, `Papers.arxiv_2406_06514.abs_gpPosteriorMean_sub_inner_le_srinivas`, `Papers.arxiv_2406_06514.abs_gpPosteriorMean_sub_inner_le_srinivas_rkhs`, and `Papers.arxiv_2406_06514.abs_gpPosteriorMean_sub_inner_le_srinivas_anytime`.

4. **Regularization Parameter & Duplicate $\lambda_N$ Scaling in Appendix B.2 (, Eqs. (8)–(11) and unnumbered displays, `root.tex:800–842`)**:
   - **Source statement**: Uses $(K + \lambda_N^2 I_N)^{-1}$ in Eqs. (8)–(9) (, `root.tex:801–804`) for the kernel posterior, $(\Phi^\top \Phi + \lambda_N I_D)^{-1}$ in Eqs. (10)–(11) (, `root.tex:824–827`) for random features, and multiplies $G_{\mathrm{ADPRF}}(x)$ by an extra factor of $\lambda_N$ in the unnumbered display at `root.tex:832–833` (and similarly `root.tex:840` for $G_{\mathrm{ADRF}}(x)$) despite $\lambda_N$ already being inside the definition of $G_{\mathrm{ADPRF}}(x)$.
   - **Analysis**: Unless $\lambda_N = 1$, $(K + \lambda_N^2 I_N)^{-1} \neq (K + \lambda_N I_N)^{-1}$ (`Papers.arxiv_2406_06514.erratum_appA2_regularization_mismatch_counterexample`), and the second $\lambda_N$ factor at `root.tex:832–833, 840` scales $\hat{\sigma}_x(u)^2$ by $\lambda_N^2$ instead of $\lambda_N$ (`Papers.arxiv_2406_06514.erratum_appA2_double_lambda_counterexample`).
   - **Formalization & repair**: Counterexamples proved in `Papers/arxiv_2406_06514/PosteriorAnalysis.lean`; consistent regularization $\mathrm{reg} = \lambda_N > 0$ and single-factor variance matrices `adpRfVarMatrix` / `adRfVarMatrix` proved in `Papers/arxiv_2406_06514/AffinePosteriors.lean`.

5. **Frobenius Norm, Reversed Variance-to-Std Condition, Observation Norm Bound, and Union Bound in Appendix B.3 / Proposition 2 (, unnumbered display and Step 1 Eq. (12), `root.tex:855–938`)**:
   - **Source statement & proof**:
     1. Step 3 (`root.tex:899–903`) bounds $\|[ \|u_i\|_2 \|u_j\|_2 + 1 ]_{i,j}\|_2$ and $\|[ \|u_x\|_2 \|u_i\|_2 + 1 ]_i\|_2$ using the largest singular value $\sigma_{\max}(U)$ rather than the Frobenius norm $\|U\|_F = (\sum_{i=1}^N \|u_i\|_2^2)^{1/2}$ (and writes $m+1$ in place of $N$ at `root.tex:900`, and omits the square on $\sigma_{\max}$ in Proposition 2's $\Delta_\mu$ formula at `root.tex:868`). For $U = I_2$ ($N = m = 2$, $\sigma_{\max}(U) = 1$, $\|U\|_F = \sqrt{2}$), $\sigma_{\max}(U)^2 + N = 3 < 4$ and $\sigma_{\max}(U)\|u_x\|_2 + \sqrt{N} = 2\sqrt{2} < 2 + \sqrt{2}$ (`Papers.arxiv_2406_06514.erratum_prop2_frobenius_vs_spectral_counterexample`).
     2. Step 4 (`root.tex:915`) bounds $\|z\|_2$ implicitly as $\sqrt{N}\sigma_n$, whereas noisy observations $z_i = \langle w, \varphi(s_i) \rangle + \eta_i$ with $\|w\| \le B$ and $|\eta_i| \le \sigma_n$ satisfy the deterministic Euclidean bound $\|z\|_2 \le B\sqrt{\sum_{i=1}^N k(s_i, s_i)} + \sqrt{N}\sigma_n$ (`Papers.arxiv_2406_06514.prop2DataBound`).
     3. Step 5 (`root.tex:921–928`) invokes $|\sigma_x(u) - \hat{\sigma}_x(u)| \le |\sigma_x(u)^2 - \hat{\sigma}_x(u)^2|$ under the stated reversed condition `"Assume \sigma_x(u) + \hat{\sigma}_x(u) \le 1"` (`root.tex:921`), and omits the $\|u_x\|_2^2$ diagonal kernel perturbation and $\sqrt{N}$ factor on $\|k_s\|_2$. Because $|\sigma^2 - \hat{\sigma}^2| = |\sigma - \hat{\sigma}|(\sigma + \hat{\sigma})$, the inequality holds when $\sigma + \hat{\sigma} \ge 1$ and fails when $\sigma + \hat{\sigma} < 1$ (e.g., $\sigma = 1/2$, $\hat{\sigma} = 0$ gives $|\sigma - \hat{\sigma}| = 1/2 > 1/4 = |\sigma^2 - \hat{\sigma}^2|$; `Papers.arxiv_2406_06514.erratum_prop2_std_diff_reversed_sum_counterexample`).
     4. Step 6 (`root.tex:930–938`) combines the GP confidence event (failure probability $\le \delta_1$) and the random-feature approximation event (failure probability $\le \delta_2$) into a simultaneous $1 - (\delta_1 + \delta_2)$ union-bound safety guarantee.
   - **Formalization & repair**: Perturbation helpers and counterexamples proved in `Papers/arxiv_2406_06514/PerturbationBounds.lean`; assembled repaired perturbation bounds and two-event $1 - (\delta_1 + \delta_2)$ union-bound safety guarantees (`Papers.arxiv_2406_06514.abs_target_sub_rfPosteriorMean_le_prop2_repaired`, `Papers.arxiv_2406_06514.abs_target_sub_rfPosteriorMean_le_prop2_poly`, `Papers.arxiv_2406_06514.abs_target_sub_rfPosteriorMean_le_prop2_uncond_poly`, `Papers.arxiv_2406_06514.abs_target_sub_rfPosteriorMean_le_prop2_of_one_le_std_add`, `Papers.arxiv_2406_06514.abs_target_sub_rfPosteriorMean_le_prop2_paperParams`, `Papers.arxiv_2406_06514.rfCcfSocp_probabilistic_safety`, `Papers.arxiv_2406_06514.rfCcfSocp_probabilistic_safety_srinivas`, `Papers.arxiv_2406_06514.rfCcfSocp_probabilistic_safety_poly`, `Papers.arxiv_2406_06514.rfCcfSocp_probabilistic_safety_uncond_poly`, `Papers.arxiv_2406_06514.rfCcfSocp_probabilistic_safety_srinivas_uncond_poly`, `Papers.arxiv_2406_06514.rfCcfSocp_probabilistic_safety_union_bound`, and `Papers.arxiv_2406_06514.rfCcfSocp_probabilistic_safety_union_bound_witness`) proved in `Papers/arxiv_2406_06514/SafetyBounds.lean`, and end-to-end ADP/AD union-bound safety theorems and witnesses proved in `Papers/arxiv_2406_06514/CompoundSafetyBounds.lean`.

6. **Componentwise-to-Compound RKHS Membership for the AD Kernel in Proposition 2 (, Appendix B.3, `root.tex:856`)**:
   - **Source statement**: Assumes each $i$-th component of $\varphi_C$ lies in $\mathcal{H}_{k_i}$ with bounded RKHS norm ($i = 1, \dots, m+1$) and applies the compound RKHS confidence bound for either the ADP kernel $k_c$ or the AD kernel $k_d$.
   - **Analysis**: For the ADP kernel $k_c$, componentwise RKHS membership $f_i \in \mathcal{H}_{k_i}$ unconditionally implies $(x, u) \mapsto \sum_{i=1}^{m+1} y_i f_i(x) \in \mathcal{H}_{k_c}$ with $\|g\|_{k_c}^2 \le \sum_{i=1}^{m+1} \|f_i\|_{k_i}^2$ (`Papers.arxiv_2406_06514.exists_rkhs_mem_adpKernel_of_components`). For the AD kernel $k_d$, however, all compound RKHS elements satisfy $g(0, u) = (\sum_{i=1}^{m+1} y_i) g(0, 0)$ (`Papers.arxiv_2406_06514.inner_adKernel_zero_state_eq`), so $(x, u) \mapsto \sum_{i=1}^{m+1} y_i f_i(x)$ belongs to $\mathcal{H}_{k_d}$ if and only if $f_1(0) = \dots = f_{m+1}(0) = c$ (`Papers.arxiv_2406_06514.adCompound_rkhs_iff`).
   - **Formalization & repair**: Counterexample proved in `Papers.arxiv_2406_06514.erratum_prop2_ad_componentwise_rkhs_counterexample`, sharp centered AD RKHS embedding proved in `Papers.arxiv_2406_06514.exists_rkhs_mem_adKernel_of_centered`, and end-to-end ADP/AD deterministic and random-feature union-bound safety proved in `Papers.arxiv_2406_06514.rfCcfSocp_probabilistic_safety_adp_uncond_poly`, `Papers.arxiv_2406_06514.rfCcfSocp_probabilistic_safety_ad_uncond_poly`, `Papers.arxiv_2406_06514.rfCcfSocp_probabilistic_safety_adp_union_bound`, `Papers.arxiv_2406_06514.rfCcfSocp_probabilistic_safety_ad_union_bound`, `Papers.arxiv_2406_06514.rfCcfSocp_probabilistic_safety_adp_witness`, and `Papers.arxiv_2406_06514.rfCcfSocp_probabilistic_safety_ad_witness` (`Papers/arxiv_2406_06514/KernelRKHSBridges.lean` and `Papers/arxiv_2406_06514/CompoundSafetyBounds.lean`).

7. **Input Matrix Dimension in Appendix E.1 (, Eq. (23), `root.tex:1093`)**:
   - **Source statement**: Sets $u := [\tau_1, \tau_2]^\top \in \mathbb{R}^2$ and $B := [1, 1]^\top \in \mathbb{R}^{2 \times 1}$ in the manipulator equation $M(q)\ddot{q} + C(q, \dot{q})\dot{q} = \tau_g(q) + B u$.
   - **Analysis**: Matrix-vector multiplication $B u$ requires $B \in \mathbb{R}^{2 \times 2}$ when $u \in \mathbb{R}^2$ (`Papers.arxiv_2406_06514.erratum_dip_input_matrix_counterexample`).
   - **Formalization & repair**: Counterexample and $2 \times 2$ identity actuation matrix $B = I_2$ matching the Euler–Lagrange equations (Eq. (18) and the unnumbered Lagrange equations at `root.tex:1072–1083`) proved in `Papers/arxiv_2406_06514/DoublePendulum.lean`.

## Scope Notes

- Empirical simulation experiments, Runge–Kutta numerical integration runs, training-time plots, and figure comparisons (Sections 3.3 and 4, Appendix C, and Appendices E.2–E.4) are outside the scope of mathematical theorem formalization, while all mathematical models, objectives, constraints, and certificate stability/safety guarantees underlying those sections are formalized.
