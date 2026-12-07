# Formalization of `arXiv:2403.08220v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Derivative-informed neural operator acceleration of geometric MCMC for infinite-dimensional Bayesian inverse problems* (manuscript title in `main.tex`: *Efficient Geometric Markov Chain Monte Carlo for Nonlinear Bayesian Inversion Enabled by Derivative-Informed Neural Operators*)
- **Author(s)**: Lianghao Cao, Thomas O'Leary-Roseberry, Omar Ghattas
- **Copyright**: Copyright © 2024 Lianghao Cao, Thomas O'Leary-Roseberry, Omar Ghattas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.08220 (`arXiv:2403.08220v2`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all theoretical definitions, constructions, lemmas, propositions,
theorems, and MCMC reversibility results from Sections 2–5 and Appendices A–D of `arXiv:2403.08220v2`
in Lean 4 inside `namespace Papers.arxiv_2403_08220`. All proofs are verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Sections 6–8 and Appendices E–F of the source manuscript consist of empirical PDE benchmarks,
step-size tuning tables, chain diagnostics, and numerical plots without mathematical theorems and
are outside the theorem-proving scope of this formalization. Eight compiled-source discrepancies
identified during formalization are documented with compiling infinite-dimensional counterexamples
and repaired statements under `## Formalization Notes` below.

## Canonical Carriers

- **Parameter space**: real separable Hilbert space `M` with trace-class positive covariance
  operator `C_pr` (`(TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M`), Gaussian prior
  `ProbabilityTheory.hilbertGaussian 0 C_pr`, and Cameron–Martin space
  `ContinuousLinearMap.EnergySpace C_pr` (`CMParamSpace C_pr`).
- **Observable space**: finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin d_y)` equipped
  with the inverse-noise-covariance weighted inner product (`obsWeightedInner`, `obsWeightedNorm`).
- **Bayesian posterior & MCMC kernels**: Gibbs posterior `ProbabilityTheory.gibbsPosterior`,
  preconditioned Crank–Nicolson (`pCN`) proposal kernel, Metropolis–Hastings kernel, and two-stage
  delayed-acceptance (`DA`) MCMC kernel from `PaperLib`.

## Module Map

| Module | Source sections | Main declarations |
| :--- | :--- | :--- |
| `GaussianPrior.lean` | Sec. 2.1–2.3 | `obsWeightedInner`, `CMParamSpace`, `cmEmbedding`, `priorMeasure`, `dataMisfit`, `posteriorPartition`, `posteriorMeasure`, `isProbabilityMeasure_posteriorMeasure` |
| `StochasticDifferentiability.lean` | Sec. 2.3, App. A (`lem:sder`) | `HasStochasticDeriv`, `HasGateauxDeriv`, `hasStochasticDeriv_of_hasGateauxDeriv`, `stochasticDeriv_not_implies_gateauxDeriv_witness`, `cameronMartin_shift_dichotomy` |
| `BayesianInversion.lean` | Sec. 2.4–2.8, App. B | `stochasticAdjoint`, `ppg`, `ppGNH`, `localPostCov`, `stochasticHessianDataMisfit`, `pcnProposalKernel`, `isReversible_pcnProposal`, `isReversible_pcnKernel`, `isReversible_daTransitionKernel` |
| `GaussianSobolev.lean` | Sec. 3 (`thm:log-sobolev`, `thm:poincare`) | `l2PriorNorm`, `obsHSNorm`, `MemGaussianH1Scalar`, `MemGaussianH1`, `gaussian_logSobolev`, `gaussian_poincare`, `jacobian_frobeniusSq_eq_obsHSNormSq` |
| `ReducedBasis.lean` | Sec. 4.1–4.4, Sec. 5.3 (`lemm:gauss_rv`), App. D | `paramDecoder`, `paramEncoderCM`, `paramProjCM`, `reducedProj`, `complProj`, `kleCMBasis`, `rbDINO`, `rbDINOStochDeriv`, `map_affine_priorMeasure`, `map_encoderM_priorMeasure`, `indepFun_complProj_reducedProj`, `map_splitSum_encoder_priorMeasure` |
| `SubspaceApproximation.lean` | Sec. 4.1, Sec. 4.5, App. C (`eq:error_misfit`, `eq:optimal_reduced_mapping`) | `h1OperatorLoss_rbDINO_eq_reduced_add_const`, `misfitError_L1_posterior_le`, `misfitError_L1_posterior_le_inv_partition`, `optimalReducedMap`, `optimalReducedMap_l2_optimality`, `nn_error_change_of_variables` |
| `SubspacePoincare.lean` | Sec. 4.5, App. C | `subspace_poincare_scalar`, `expectedPPGNH`, `expectedPPGNH_mem_traceClass`, `optimalReducedMap_l2_le_trace_compl` |
| `ApproximationError.lean` | Sec. 4.5, App. C (`prop:dis_error`, `prop:kle_error`) | `operatorTrace_sub_sum_range_eigenvalues`, `mcPPGNH`, `disApproxPPGNH`, `dis_l2_approximation_error`, `kle_l2_approximation_error`, `dis_tail_le_kle_tail` |
| `SurrogateGeometry.lean` | Sec. 5.1–5.2 | `surrogateReducedMisfit`, `surrogateReducedPPG`, `surrogateReducedPPGNH`, `surrogateLocalPostCov`, `surrogateMmalaDrift`, `one_add_ppGNH_comp_woodburyCM`, `surrogateLocalPostCov_eq_localPostCov` |
| `ProposalSplitting.lean` | Sec. 5.3, App. D (`prop:splitting`) | `surrogateCovFactor`, `surrogateCovFactor_cov_adjoint`, `surrogateReducedProposalMap`, `surrogate_mmala_proposal_splitting_of_abs_le_one`, `surrogate_mmala_proposal_splitting` |
| `SurrogateRadonNikodym.lean` | Sec. 5.4 | `surrogateReducedRN`, `surrogateReducedRN_pos`, `surrogateReducedRN_eq_one_of_zero`, `surrogateReducedRN_is_density_wrt_pcn`, `measurable_surrogateReducedRN_comp` |
| `SurrogateMCMC.lean` | Sec. 5.4 (`alg:mcmc`) | `surrogateMmalaTRR`, `daStageOneReducedTRR`, `daStageTwoReducedTRR`, `surrogateMmalaKernel`, `isReversible_surrogateMmalaKernel`, `daDinoMmalaKernel`, `isReversible_daDinoMmalaKernel`, `invariant_daDinoMmalaKernel` |
| `ErrataCounterexamples.lean` | Discrepancies & non-vacuity | `erratum_*_counterexample` (8 theorems), `nonvacuity_gaussian_sobolev_witness`, `nonvacuity_dis_kle_error_witness`, `nonvacuity_surrogate_mcmc_witness` |
| `Papers/arxiv-2403.08220.lean` | Umbrella export | Public re-export of all 13 modules above |

## Formalization Notes

**Stochastic Gâteaux differentiability convention (`HasStochasticDeriv`)**:
In `StochasticDifferentiability.lean`, `HasStochasticDeriv` formalizes directional convergence of
difference quotients $\mu$-almost everywhere (`∀ᵐ m ∂μ`), following Assumption 3
(`ass:stochastic_derivative`) of the manuscript, rather than convergence in $\mu$-measure as in
Bogachev (1998, 5.2.3).

Eight discrepancies were identified in the compiled LaTeX source of `arXiv:2403.08220v2`. Each
discrepancy is accompanied by a compiling infinite-dimensional counterexample on `ℓ²(ℕ, ℝ)` with a
strictly positive trace-class Gaussian prior (`l2DiagCov`, `priorMeasure l2DiagCov`) in
`Papers/arxiv_2403_08220/ErrataCounterexamples.lean`, together with the sharp repaired statement
proved in the corresponding module:

1. **Posterior normalization constant (`sec_02.tex:33`, `ass:gauss_noise`, `arXiv:2403.08220v2`)**:
   - *Printed statement*: Following Eq. (`eq:bayes_rule_gauss`), the normalization constant is
     printed as $z(\mathbf{y}) \coloneqq \mathbb{E}_{M \sim \mu}[\Phi^{\mathbf{y}}(M)]$, omitting
     $\exp(-\cdot)$ around the data misfit $\Phi^{\mathbf{y}}(M)$.
   - *Counterexample*: `Papers.arxiv_2403_08220.erratum_partition_formula_counterexample`
     (`ErrataCounterexamples.lean`). For $\mathcal{G} \equiv 0$, $\mathbf{y} = 0$, and
     $\mathbf{C}_n^{-1} = I$ on $(\ell^2(\mathbb{N}, \mathbb{R}), \mu)$, $\Phi^{\mathbf{y}} \equiv 0$
     so the printed integral evaluates to $0$, whereas the true posterior partition function is
     $\int \exp(-\Phi^{\mathbf{y}}(m))\,d\mu(m) = 1$.
   - *Repaired formalization*: `posteriorPartition` in `GaussianPrior.lean` defines
     $z(\mathbf{y}) = \int \exp(-\Phi^{\mathbf{y}}(m))\,d\mu(m)$ (`posteriorPartition_pos`,
     `isProbabilityMeasure_posteriorMeasure`).

2. **Step-size range for the pCN proposal (`sec_02.tex:127`, `eq:pCN_proposal`, `arXiv:2403.08220v2`)**:
   - *Printed statement*: The pCN proposal
     $\mathcal{Q}_{\text{pCN}}(m, \cdot) \coloneqq \mathcal{N}(sm, (1 - s^2)\mathcal{C}_{\text{pr}})$
     is accompanied by the one-sided condition $s \le 1$ instead of $|s| \le 1$ (or $s \in [-1, 1]$).
   - *Counterexample*: `Papers.arxiv_2403_08220.erratum_pcn_step_size_counterexample`
     (`ErrataCounterexamples.lean`). Taking $s = -2 \le 1$ gives $1 - s^2 = -3 < 0$, so
     $(1 - s^2)\mathcal{C}_{\text{pr}}$ fails positivity on $\ell^2(\mathbb{N}, \mathbb{R})$ and
     cannot serve as a Gaussian covariance operator.
   - *Repaired formalization*: `isReversible_pcnProposal` (`BayesianInversion.lean`) and
     `surrogate_mmala_proposal_splitting_of_abs_le_one` (`ProposalSplitting.lean`) impose
     $|s| \le 1$ (and `abs_pcnStepSize_lt_one` verifies $|s(\Delta t)| < 1$ for all $\Delta t > 0$).

3. **Extraneous logarithm in the logarithmic Sobolev inequality (`sec_03.tex:39`, `thm:log-sobolev`, `arXiv:2403.08220v2`)**:
   - *Printed statement*: Theorem `thm:log-sobolev` (citing Bogachev 1998, Theorem 5.5.1) prints
     $$\mathbb{E}_{M\sim\mu}[\mathcal{S}(M)^2 \ln|\mathcal{S}(M)|] \le \mathbb{E}_{M\sim\mu}[\|D_{\mathscr{H}_\mu}\mathcal{S}(M)\|_{\mathscr{H}_\mu}^2] + \tfrac{1}{2}\mathbb{E}_{M\sim\mu}[\mathcal{S}(M)^2] \ln\!\left(\mathbb{E}_{M\sim\mu}[\ln(\mathcal{S}(M)^2)]\right),$$
     which contains an extraneous inner $\ln$ inside $\ln(\mathbb{E}[\ln(\mathcal{S}(M)^2)])$.
   - *Counterexample*: `Papers.arxiv_2403_08220.erratum_logSobolev_extra_log_counterexample`
     (`ErrataCounterexamples.lean`). For the strictly positive constant function
     $\mathcal{S}(m) = e \in H^1_\mu(\ell^2(\mathbb{N}, \mathbb{R}))$ with
     $D_{\mathscr{H}_\mu}\mathcal{S} = 0$, the left-hand side equals $e^2$, while the printed
     right-hand side equals $\frac{1}{2} e^2 \ln 2 < e^2$.
   - *Repaired formalization*: `gaussian_logSobolev` (`GaussianSobolev.lean`) proves the standard
     Gaussian logarithmic Sobolev inequality with
     $\frac{1}{2}\mathbb{E}[\mathcal{S}(M)^2]\ln(\mathbb{E}[\mathcal{S}(M)^2])$.

4. **Surrogate data-misfit error bound and constant (`appendix.tex:50-54`, `eq:error_misfit`, `arXiv:2403.08220v2`)**:
   - *Printed statement*: Eq. (`eq:error_misfit`) in Appendix C (`appendix.tex`) omits the tilde on the second misfit in
     $\mathbb{E}_{M\sim\mu^{\mathbf{y}}}|\Phi^{\mathbf{y}}(M) - \Phi^{\mathbf{y}}(M)|$, and
     Appendix C (`appendix.tex:53`) states the bounding constant as
     $$c_{\text{misfit}} = \|\exp(-\widetilde{\Phi^{\mathbf{y}}}(\cdot))\|_{L^\infty_\mu(\mathscr{M})} \left\|\tfrac{1}{2}(\mathcal{G} + \widetilde{\mathcal{G}}) - \mathbf{y}\right\|_{L^2_\mu(\mathscr{M}; \mathscr{Y})},$$
     omitting the normalizing factor $z(\mathbf{y})^{-1}$ and evaluating the exponential factor at
     the surrogate misfit $\widetilde{\Phi^{\mathbf{y}}}$ instead of the true misfit $\Phi^{\mathbf{y}}$.
   - *Counterexample*: `Papers.arxiv_2403_08220.erratum_misfit_error_constant_counterexample`
     (`ErrataCounterexamples.lean`). For constant maps $\mathcal{G} \equiv 2$ and
     $\widetilde{\mathcal{G}} \equiv 4$ on $(\ell^2(\mathbb{N}, \mathbb{R}), \mu)$ with
     $\mathbf{y} = 0$ and $\mathbf{C}_n^{-1} = I$, the true posterior $L^1$ misfit error is $6$,
     whereas the printed right-hand side evaluates to $6 e^{-8} < 6$.
   - *Repaired formalization*: `misfitError_L1_posterior_le` and
     `misfitError_L1_posterior_le_inv_partition` (`SubspaceApproximation.lean`) prove the sharp
     bound with factor $z(\mathbf{y})^{-1}\|\exp(-\Phi^{\mathbf{y}})\|_{L^\infty_\mu}$ (and the
     sharper constant $z(\mathbf{y})^{-1}$ since $\Phi^{\mathbf{y}} \ge 0$).

5. **Squared KLE eigenvalues in Proposition 8 (`sec_04.tex:254, 258`, `appendix.tex:116, 128`, `prop:kle_error`, `arXiv:2403.08220v2`)**:
   - *Printed statement*: Proposition `prop:kle_error` and its proof in Appendix C
     (`appendix.tex:116`, `appendix.tex:128`) assert that
     $$\mathbb{E}_{M\sim\mu}\!\left[\|(\mathcal{I}_{\mathscr{M}} - \Psi_r^{\text{KLE}}(\Psi_r^{\text{KLE}})^*)M\|_{\mathscr{M}}^2\right] = \sum_{j=r+1}^\infty (\lambda_j^{\text{KLE}})^2,$$
     yielding squared eigenvalues $(\lambda_j^{\text{KLE}})^2$ in both the KLE truncation error
     bound (`sec_04.tex:254`) and the DIS-vs-KLE tail inequality (`sec_04.tex:258`). However, the
     eigenvalues $\lambda_j^{\text{KLE}}$ of $\mathcal{C}_{\text{pr}}$ are already variances (not
     standard deviations), so the expected squared norm of the residual equals
     $\sum_{j=r+1}^\infty \lambda_j^{\text{KLE}}$.
   - *Counterexample*: `Papers.arxiv_2403_08220.erratum_kle_eigenvalue_sq_counterexample`
     (`ErrataCounterexamples.lean`). On $(\ell^2(\mathbb{N}, \mathbb{R}), \text{l2DiagCov})$ with
     $\lambda_j^{\text{KLE}} = 2^{-(j+1)}$, $\mathbf{C}_n^{-1} = I$, $r = 0$, and the $1$-Lipschitz
     linear map $\mathcal{G}(m) = m_0 e_0$, all three printed claims fail strictly:
     $\mathbb{E}[\|M\|^2] = 1 > \frac{1}{3} = \sum (\lambda_j^{\text{KLE}})^2$,
     $\|\mathcal{G} - \mathcal{G}_0\|_{L^2_\mu} = \sqrt{1/2} > \sqrt{1/3}$, and
     $\sum_{j\ge 0} \lambda_j^{\text{DIS}} = \frac{1}{2} > \frac{1}{3}$.
   - *Repaired formalization*: `kle_l2_approximation_error` and `dis_tail_le_kle_tail`
     (`ApproximationError.lean`) prove the repaired bounds with unsquared tail sum
     $\sum_{j=r+1}^\infty \lambda_j^{\text{KLE}}$.

6. **Reversed residual sign in reduced surrogate gradient (`sec_05.tex:16`, `eq:surrogate_rppg`, `arXiv:2403.08220v2`)**:
   - *Printed statement*: Eq. (`eq:surrogate_rppg`) writes
     $\widetilde{\mathbf{g}_r}(\mathbf{m}_r) \coloneqq \partial_{\mathbf{m}_r} f_{\text{NN}}(\mathbf{m}_r)^T (\mathbf{V}^*\mathbf{y} - f_{\text{NN}}(\mathbf{m}_r))$,
     which reverses the sign of the residual relative to the prior-preconditioned gradient
     `eq:ppg` ($D_{\mathscr{H}_\mu}\Phi^{\mathbf{y}}(m) = D_{\mathscr{H}_\mu}\mathcal{G}(m)^*(\mathcal{G}(m) - \mathbf{y})$)
     and the identity $D_{\mathscr{H}_\mu}\widetilde{\Phi^{\mathbf{y}}}(m) = \Psi_r \widetilde{\mathbf{g}_r}(\Psi_r^* m)$
     at `sec_05.tex:15`.
   - *Counterexample*: `Papers.arxiv_2403_08220.erratum_surrogate_rppg_sign_counterexample`
     (`ErrataCounterexamples.lean`). For $r = d_y = 1$, $f_{\text{NN}} = \mathrm{id}$,
     $J_{f_{\text{NN}}} = I$, $\mathbf{y} = 0$, and $m = e_0$, the decoded printed vector equals the
     nonzero negative of the true surrogate prior-preconditioned gradient.
   - *Repaired formalization*: `surrogateReducedPPG` and
     `ppg_rbDINO_eq_paramDecoder_surrogateReducedPPG` (`SurrogateGeometry.lean`) use
     $f_{\text{NN}}(\mathbf{m}_r) - \mathbf{V}^*\mathbf{y}$.

7. **Exponent sign in the covariance transformation factor (`appendix.tex:170, 178`, Proof of `prop:splitting`, `arXiv:2403.08220v2`)**:
   - *Printed statement*: In the proof of Proposition `prop:splitting`, the covariance square-root
     operator $\widetilde{\mathcal{T}}(m)$ (and its adjoint $\widetilde{\mathcal{T}}(m)^*$) is
     printed with diagonal entries $(\widetilde{d}_j + 1)^{+1/2} - 1$ instead of
     $(\widetilde{d}_j + 1)^{-1/2} - 1$.
   - *Counterexample*: `Papers.arxiv_2403_08220.erratum_cov_factor_exponent_counterexample`
     (`ErrataCounterexamples.lean`). For $r = 1$, $\widetilde{\mathbf{P}_r} = I$, and
     $\widetilde{d}_0 = 3$ on $(\ell^2(\mathbb{N}, \mathbb{R}), \text{l2DiagCov})$, the printed
     product $\widetilde{\mathcal{T}}\mathcal{C}_{\text{pr}}\widetilde{\mathcal{T}}^*$ scales
     $\mathcal{C}_{\text{pr}} e_0$ by $4$, whereas the local posterior covariance
     $\widetilde{\mathcal{C}_{\text{post}}}$ scales it by $1/4$.
   - *Repaired formalization*: `surrogateCovFactor` and `surrogateCovFactor_cov_adjoint`
     (`ProposalSplitting.lean`) use $(\widetilde{d}_j + 1)^{-1/2} - 1$.

8. **Additive instead of multiplicative determinant factor in $\widetilde{\rho_{0,r}}$ (`sec_05.tex:96`, `arXiv:2403.08220v2`)**:
   - *Printed statement*: The closed-form reduced Radon–Nikodym derivative $\widetilde{\rho_{0,r}}$
     between the surrogate mMALA proposal and the pCN proposal prints
     $\exp(\cdots) + \prod_{j=1}^r (\widetilde{d}_j + 1)^{1/2}$ instead of
     $\exp(\cdots) \cdot \prod_{j=1}^r (\widetilde{d}_j + 1)^{1/2}$.
   - *Counterexample*: `Papers.arxiv_2403_08220.erratum_surrogate_rn_add_det_counterexample`
     (`ErrataCounterexamples.lean`). For $r = 1$, $\Delta t = 4$ ($s = 0$),
     $\widetilde{\mathbf{P}_r} = I$, $\widetilde{d} = 0$, $\widetilde{\mathbf{g}_r} = 0$, and
     $m_1 = 0$, the printed formula is identically $2$, so its integral against the pCN proposal
     equals $2 \neq 1$ and it cannot be a probability density.
   - *Repaired formalization*: `surrogateReducedRN` and `surrogateReducedRN_is_density_wrt_pcn`
     (`SurrogateRadonNikodym.lean`) multiply by $\prod_{j=1}^r (\widetilde{d}_j + 1)^{1/2}$ and
     prove the exact Radon–Nikodym identity on the infinite-dimensional Hilbert space.
