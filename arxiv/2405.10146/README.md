# Formalization of *Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arne Bouillon, Toon Ingelaere, and Giovanni Samaey, *Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods* (`arXiv:2405.10146v2`, `ms.tex`).

## Source & Attribution

- **Title**: *Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods*
- **Author(s)**: Arne Bouillon, Toon Ingelaere, Giovanni Samaey
- **Copyright**: Copyright © 2024 Arne Bouillon, Toon Ingelaere, Giovanni Samaey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.10146 (`arXiv:2405.10146v2`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions and theorems in `Papers.arxiv_2405_10146` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, built directly on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`EuclideanSpace ℝ (Fin d)`, `selfAdjoint (Matrix n n ℝ)`, `Matrix.PosDef`, `Matrix.PosSemidef`, `MeasureTheory.MemLp`, `ProbabilityTheory.HasLaw`, `ProbabilityTheory.stdGaussian`, `ProbabilityTheory.crossCovMatrix`, `ProbabilityTheory.canonicalWienerMeasure`, `ProbabilityTheory.ornsteinUhlenbeckPathwise`, and `TauCeti.covMatrix`).

**Formalized scope**:
- **Sections 1–6**: Problem setup and particle update formulations for EnKF, DEnKF, EKI, and EKS (Section 1.1, Examples 1–4); $L^p$ / $L^{\ge 2}$ calculus, Properties 1–4 (generalized Hölder, norm ordering, $L^p$ monotonicity, Marcinkiewicz–Zygmund inequality), Loewner matrix inequalities, and asymptotic calculus (Section 2); single-level and multilevel ensemble simulation algorithms (Section 3, Equations (10)–(13)); Assumptions 1–3 and Remark 2 (Section 4.1); Theorem 1 (Equations (16)–(18)), Theorem 2 (Equations (19)–(21)), and Remark 3 (Section 4.2); and all intermediate proofs in Sections 5 and 6 (Lemmas 1–5 and Corollary 1).
- **Appendix A**: Verification of Assumption 3 for sample means (Lemma 6) and sample (cross-)covariances (Lemma 7, `ms.tex:533–538`), positive semidefinite spectral projection $I^+$ (Remark 5, Equation (29)), Assumption 2 for EnKF and enlarged-space EKI (Lemma 8), DEnKF (Lemma 9), matrix square-root $L^p$ continuity (Lemma 10), both stabilized explicit EKS and exact implicit EKS (Lemma 11), and end-to-end Theorem 1–2 instantiations for all four methods.
- **Section 7.1**: Ornstein–Uhlenbeck state estimation (Equation (26)) with DEnKF and Milstein discretization hierarchy ($\beta = 2$, $\gamma = 1$) on canonical Wiener path space, using cycle-shifted `[n, n + 1]` Brownian increments (`wienerShift`, `ouExactModelStep`, `ouMilsteinModelStep`, `ouNoise`, with mutual independence proved in `iIndepFun_wienerUnitIncrement` and `iIndepFun_ouNoise`) to prove Assumption 1 (`isModelHierarchy_ouMilsteinStep`) and the resulting multilevel ($\mathrm{RMSE} \lesssim (\mathrm{Cost}^{\mathrm{ML}})^{-(1-\delta)/2}$) and single-level ($\mathrm{RMSE} \lesssim (\mathrm{Cost}^{\mathrm{SL}})^{-1/3}$) asymptotic rates.

**Statement discrepancies & repairs**:
- Five statement/proof discrepancies found in `arXiv:2405.10146v2` are logged, witnessed by counterexample theorems under standard Lean axioms, and sharply repaired in [Formalization Notes](#formalization-notes) — notably Equation (18) (`ms.tex:285`) when $\beta = \gamma$ (where two-sided $\mathrm{Cost} \eqsim \varepsilon^{-(2+\delta)}$ is refuted and replaced by the sharp equivalence $\mathrm{Cost} \eqsim \varepsilon^{-2}(\log_2 \varepsilon^{-1})^3$) and Appendix A EKS (Lemma 11, `ms.tex:589–601`). Explicit side conditions added for the two-sided cost lower bounds and EKS horizon are also documented in [Formalization Notes](#formalization-notes).

## Empirical Scaling Simulations and Discussion Prose

- **Section 7.2 (`ms.tex:478–505`, Darcy flow Bayesian inversion, Equation (27))** and **Remark 4 (`ms.tex:481–483`)**: The paper's 2D Darcy PDE scaling experiment with adaptive time steps ($\tau_n$ chosen per ensemble) and $N(\varepsilon) \eqsim \varepsilon^{-\delta}$ relies explicitly on heuristic assumptions stated without proof in `ms.tex:481–483` (assuming $N$-independent implicit constants and absence of the $\log_2(\varepsilon^{-1})^N$ factor; Section 8 at `ms.tex:520` explicitly leaves $N$-uniform convergence bounds as an open question). This empirical PDE simulation and adaptive heuristic are not formalized.
- **Numerical simulation plots and prose discussion**: Empirical RMSE-vs-cost plots referenced at `ms.tex:467` (Figure 1, `figures/ornstein-uhlenbeck.{pdf,pdf_tex,svg}`) and `ms.tex:501` (Figure 2, `figures/darcy.{pdf,pdf_tex,svg}`), whose underlying simulation scripts reside in an external repository, and the non-theorem discussion and conclusion prose in Sections 7.3 and 8 (`ms.tex:507–521`) are outside the formalized theorem set.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2405_10146` across the leaf modules in [`Papers/arxiv_2405_10146/`](Papers/arxiv_2405_10146/):

| Module | Summary |
| :--- | :--- |
| [`SqrtPerturbation.lean`](Papers/arxiv_2405_10146/SqrtPerturbation.lean) | Operator/matrix van Hemmen–Ando square-root bounds, spectral projection $I^+$, Kalman gain bounds, EKS regularizer congruence bounds, and `Fin 2` non-contraction counterexample |
| [`LpTools.lean`](Papers/arxiv_2405_10146/LpTools.lean) | Section 2 $L^{\ge 2}$ space (`MemLpGeTwo`), `rvLpNorm`, Properties 1–4 (generalized Hölder, norm ordering, monotonicity, Marcinkiewicz–Zygmund), Loewner bounds, `AsymptoticLe` ($\lesssim$) / `AsymptoticEquiv` ($\eqsim$) |
| [`StepDynamics.lean`](Papers/arxiv_2405_10146/StepDynamics.lean) | Model evaluation (`evalModel`) and step-indexed mean-field, single-level, multilevel, and auxiliary ensemble recursions (`*Step`) |
| [`Framework.lean`](Papers/arxiv_2405_10146/Framework.lean) | MLMC telescoping, single/multilevel product probability spaces, step-independent specialization of dynamics, Assumptions 1–3, Remark 2, level/sample-count choices and costs |
| [`SampleStatistics.lean`](Papers/arxiv_2405_10146/SampleStatistics.lean) | Gaussian $L^{\ge 2}$ moments, population/sample means, bridges to `ProbabilityTheory.crossCovMatrix` / `TauCeti.covMatrix`, and concrete bounds for sample mean and (cross-)covariance estimators |
| [`BridgeParticles.lean`](Papers/arxiv_2405_10146/BridgeParticles.lean) | $L^{\ge 2}$ propagation along mean-field and auxiliary trajectories, Lemma 1, Corollary 1, Lemma 3, geometric-sum/level bounds |
| [`SingleLevelConvergence.lean`](Papers/arxiv_2405_10146/SingleLevelConvergence.lean) | Single-level allocation `slSampleCount`, Section 6 Lemma 5, and Theorem 2 (step-indexed and step-independent forms) |
| [`MultilevelConvergence.lean`](Papers/arxiv_2405_10146/MultilevelConvergence.lean) | Multilevel allocation predicate `IsMlSampleAllocation`, coupled auxiliary ensemble, Remark 3 log-power domination, and Section 5 Lemma 2 |
| [`MultilevelRates.lean`](Papers/arxiv_2405_10146/MultilevelRates.lean) | Section 5 Lemma 4, Theorem 1 error bound (Equation (17)), and Remark 3 polynomial error rate (step-indexed and step-independent forms) |
| [`MultilevelCost.lean`](Papers/arxiv_2405_10146/MultilevelCost.lean) | Exact cost asymptotics across $\beta > \gamma$, $\beta < \gamma$, and $\beta = \gamma$, combined Theorem 1, and Equation (18) $\beta = \gamma$ counterexample and witness |
| [`EstimatorVerification.lean`](Papers/arxiv_2405_10146/EstimatorVerification.lean) | Uniform local boundedness (`IsLocallyBoundedFamily`), `selfAdjointCov`/`selfAdjointSampleCov`, Appendix A Lemma 6 and Lemma 7 (`ms.tex:533–538`) |
| [`MethodVerification.lean`](Papers/arxiv_2405_10146/MethodVerification.lean) | EnKF, DEnKF, and EKI update maps, Lemma 8, enlarged-space EKI equivalence, Lemma 9, and Lemma 10 |
| [`EksVerification.lean`](Papers/arxiv_2405_10146/EksVerification.lean) | Explicit and implicit EKS updates (`eksUpdate`, `eksImplicitUpdate`), Lemma 11, backward kernel propagation to $n = 0$, and EKS discrepancy witnesses |
| [`MethodInstantiations.lean`](Papers/arxiv_2405_10146/MethodInstantiations.lean) | Remark 5 single-level PSD identity and end-to-end Theorems 1–2 and Remark 3 instantiations for EnKF, DEnKF, EKI, explicit EKS, and implicit EKS |
| [`OrnsteinUhlenbeckExample.lean`](Papers/arxiv_2405_10146/OrnsteinUhlenbeckExample.lean) | Section 7.1 Ornstein–Uhlenbeck DEnKF state estimation with Milstein hierarchy ($\beta = 2, \gamma = 1$) on canonical Wiener space using independent `[n, n + 1]` increments |

## Source Correspondence

Key declarations in `Papers.arxiv_2405_10146` mapped to `ms.tex`:

- **Section 1.1**:
  - EnKF (Example 1, Equation (2)): `enkfFilterForm`, `enkfUpdate`, `enkfUpdate_eq_enkfFilterForm`
  - DEnKF (Example 2, Equation (3)): `denkfFilterForm`, `denkfUpdate`, `denkfUpdate_eq_denkfFilterForm`
  - EKI (Example 3, Equation (6)): `ekiGain`, `ekiUpdate`, `enkfUpdate_enlarged_fst_eq_ekiUpdate`
  - EKS (Example 4, Equation (7)): `eksImplicitEq`, `eksImplicitUpdate`, `eksImplicitEq_iff`, `eksUpdate`
- **Section 2**:
  - $L^p$ / $L^{\ge 2}$ & asymptotics: `rvLpNorm`, `MemLpGeTwo`, `AsymptoticLe`, `AsymptoticEquiv`
  - Property 1: `rvLpNorm_bilin_le_of_holder`, `rvLpNorm_bilin_le_two_mul`
  - Property 2: `norm_integral_le_integral_norm`, `norm_integral_le_rvLpNorm`
  - Property 3: `rvLpNorm_le_of_ae_norm_le`, `rvLpNorm_le_of_norm_le`
  - Property 4: `rvLpNorm_sampleMean_le_of_iIndepFun_mean_zero_euc`, `exists_sharp_rvLpNorm_sampleMean_euc`
- **Sections 3–4**:
  - Dynamics & measures (Equations (10)–(13)): `meanFieldParticle`, `meanFieldParticleStep`, `slEnsembleMeasure`, `slEnsembleParticle`, `slEnsembleParticleStep`, `mlEnsembleMeasure`, `mlParticlePair`, `mlThetaHat`, `mlThetaHatStep`, `auxParticle`, `auxParticleStep`
  - Assumptions 1–3: `IsModelHierarchy`, `IsUpdateLipschitzOn`, `IsUpdateLipschitz`, `IsEstimatorRegular`
  - Remark 2 (Equation (15)): `meanFieldTheta_sub_le`
  - Theorem 1 (Equations (16)–(18)): `multilevel_convergence_and_cost`, `multilevel_convergence_and_cost_mlSampleCount`, `multilevel_convergence_and_cost_step`, `multilevel_convergence_and_cost_mlSampleCount_step`
  - Theorem 2 (Equations (19)–(21)): `singleLevel_convergence_and_cost`, `singleLevel_convergence_and_cost_slSampleCount`, `singleLevel_convergence_and_cost_step`, `singleLevel_convergence_and_cost_slSampleCount_step`
  - Remark 3: `asymptoticLe_mul_logb_pow_rpow_one_sub`, `mlEnsembleQoI_error_asymptoticLe_rpow_one_sub`, `mlEnsembleQoIStep_error_asymptoticLe_rpow_one_sub`
- **Sections 5–6**:
  - Lemma 1 & Corollary 1: `meanFieldParticle_sub_auxParticle_le_uniform`, `auxParticle_succ_sub_auxParticle_le`
  - Lemma 2 (Equation (23)): `mlThetaHat_aux_sub_theta_aux_le`, `mlThetaHatStep_aux_sub_theta_aux_le`
  - Lemma 3: `theta_auxParticle_sub_meanField_le`
  - Lemma 4 (Equation (24)): `mlFineParticle_sub_aux_le`, `mlCoarseParticle_sub_aux_le`, `mlThetaHat_sub_meanField_le`, `mlThetaHatDag_sub_meanField_le`
  - Lemma 5 (Equation (25)): `slEnsembleParticle_sub_meanField_le`, `slThetaHat_sub_meanField_le`, `slThetaHatDag_sub_meanField_le`
- **Appendix A & Section 7.1**:
  - Lemma 6: `isEstimatorRegular_meanVec_state`, `isEstimatorRegular_meanVec_model`
  - Lemma 7 (`ms.tex:533–538`): `isEstimatorRegular_cov_state`, `isEstimatorRegular_selfAdjointCov_model`, `isEstimatorRegular_crossCov_state_model`
  - Remark 5 (Equation (29)): `enkfUpdate_selfAdjointSampleCov_eq`, `denkfUpdate_selfAdjointSampleCov_eq`, `ekiUpdate_selfAdjointSampleCov_eq`, `eksUpdate_selfAdjointSampleCov_eq`, `eksImplicitUpdate_selfAdjointSampleCov_eq`
  - Lemmas 8–10: `isUpdateLipschitz_enkfUpdate`, `isUpdateLipschitz_ekiUpdate`, `isUpdateLipschitz_denkfUpdate`, `rvLpNorm_cfcSqrt_sub_le_sqrt_two_div`
  - Lemma 11 & end-to-end instantiations: `isUpdateLipschitzOn_eksUpdate`, `isUpdateLipschitzOn_eksImplicitUpdate`, `enkf_*`, `denkf_*`, `eki_*`, `eks_*`, `eksImplicit_*`
  - Section 7.1 Ornstein–Uhlenbeck (Equation (26)): `wienerShift`, `measurePreserving_wienerShift`, `wienerUnitIncrement`, `iIndepFun_wienerUnitIncrement`, `iIndepFun_ouNoise`, `ouExactModelStep`, `ouMilsteinModelStep`, `isModelHierarchy_ouMilstein`, `isModelHierarchy_ouMilsteinStep`, `ou_denkf_multilevel_convergence_and_cost`, `ou_denkf_mlEnsembleQoI_error_asymptoticLe_cost_rpow`, `ou_denkf_singleLevel_convergence_and_cost`, `ou_denkf_slEnsembleQoI_error_asymptoticLe_cost_rpow`

## Formalization Notes

Statement discrepancies, formalization repairs, and explicit side conditions encountered while formalizing Arne Bouillon, Toon Ingelaere, and Giovanni Samaey, *Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods* (`arXiv:2405.10146v2`, `ms.tex`).

### Summary

1. **Theorem 1, Equation (18) (`ms.tex:285`)**: The two-sided equivalence $\mathrm{Cost} \eqsim \varepsilon^{-(2+\delta)}$ for $\beta = \gamma$ fails for every $\delta > 0$; the sharp rate is $\mathrm{Cost} \eqsim \varepsilon^{-2}(\log_2 \varepsilon^{-1})^3$, with one-sided upper bound $\mathrm{Cost} \lesssim \varepsilon^{-(2+\delta)}$.
2. **Lemma 11, explicit vs. implicit noise term in EKS (`ms.tex:589` vs. `ms.tex:116`)**: Solving Equation (7) (Example 4) for $u_{n+1}^j$ applies $(I + \tau_n \theta^{(1)} \Gamma_0^{-1})^{-1}$ to the noise term as well, whereas Equation (31) (`ms.tex:589`) leaves the noise term unpremultiplied. Both forms satisfy Lemma 11 and Theorems 1–2.
3. **Lemma 11, missing $I^+$ projection in the EKS regularizer (`ms.tex:589`)**: Equation (31) (`ms.tex:589`) applies $I^+$ inside $\sqrt{2\tau_n I^+(\theta^{(1)})}$ but omits it inside $(I + \tau_n \theta^{(1)} \Gamma_0^{-1})^{-1}$, violating local Lipschitz continuity (`IsUpdateLipschitzOn`) under multilevel perturbations. Applying $I^+$ inside the regularizer repairs the statement.
4. **Lemma 11, non-contraction of $(I + \tau_n \theta^{(1)} \Gamma_0^{-1})^{-1}$ (`ms.tex:598–601`)**: The proof asserts $\lvert (I + \tau_n \theta_2^1 \Gamma_0^{-1})^{-1} \rvert \le 1$, which can fail in dimension $\ge 2$ when $\theta^{(1)} \succeq 0$ and $\Gamma_0 \succ 0$ do not commute. Congruence via $\sqrt{\Gamma_0}$ yields a valid bound depending on the condition number of $\sqrt{\Gamma_0}$.
5. **Minor Appendix A sign and $n = 0$ notes (`ms.tex:573`, `ms.tex:583`)**: A sign typo in the middle norm of the DEnKF proof (`ms.tex:573`) and propagation of the EKS covariance lower bound $\mathbb{C}[\bar u_n] \succeq \mu I$ from $n > 0$ (`ms.tex:583`) backward to $n = 0$ (for $1 < N$).
6. **Explicit side conditions for two-sided cost lower bounds and EKS horizon**: `IsModelHierarchyCostLower` and `0 < N` are made explicit for the lower-bound direction of $\mathrm{Cost} \eqsim \cdots$ in Theorems 1–2 (all upper bounds hold without them), and `1 < N` is required in the EKS instantiations so that $n = 1$ lies in $0 < n < N$ for backward covariance propagation to $n = 0$.

---

### 1. Theorem 1, Equation (18): Two-Sided Cost Equivalence When $\beta = \gamma$ (`ms.tex:285`)

- **Compiled source**: Theorem 1 (`ms.tex:282–288`, Equation (18)) in `arXiv:2405.10146v2` states that under Equation (16) ($J_\ell \eqsim L^2 2^{\beta(L - \ell)}$ when $\beta = \gamma$), $\mathrm{Cost} \eqsim \varepsilon^{-(2+\delta)}$ for any $\delta > 0$.
- **Discrepancy**: In the paper's notation (`ms.tex:171`), $f \eqsim g$ denotes two-sided domination ($f \lesssim g$ and $g \lesssim f$). Because $L = \lfloor 2\log_2(\varepsilon^{-1})/\beta \rfloor$, the total computational cost in the $\beta = \gamma$ regime equals $\Theta(\varepsilon^{-2} (\log_2 \varepsilon^{-1})^3)$, which satisfies $\mathrm{Cost} \lesssim \varepsilon^{-(2+\delta)}$ for every $\delta > 0$ but grows strictly slower than $\varepsilon^{-(2+\delta)}$ as $\varepsilon \to 0^+$. Thus $\varepsilon^{-(2+\delta)} \not\lesssim \mathrm{Cost}$ and the two-sided $\eqsim$ fails for every $\delta > 0$.
- **Lean refutation & non-vacuous witness (standard Lean axioms)**:
  - `Papers.arxiv_2405_10146.mlAlgorithmCost_beta_eq_gamma_not_asymptoticEquiv` ([`MultilevelCost.lean`](Papers/arxiv_2405_10146/MultilevelCost.lean)): proves `¬ AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε) (J ε)) (fun ε ↦ ε ^ (-(2 + δ)))` under all standing Theorem 1 hypotheses whenever `β = γ` and `0 < δ`.
  - `Papers.arxiv_2405_10146.exists_ml_beta_eq_gamma_eq_one_erratum_witness` ([`MultilevelCost.lean`](Papers/arxiv_2405_10146/MultilevelCost.lean)): exhibits a concrete, non-degenerate 1D Gaussian system on `EuclideanSpace ℝ (Fin 1)` with `β = γ = 1` satisfying every Theorem 1 assumption, establishing `mlAlgorithmCost ... ≂ ε ^ (-2) * (log₂ ε⁻¹) ^ 3` and `∀ δ > 0, ¬ AsymptoticEquiv ... (fun ε ↦ ε ^ (-(2 + δ)))`.
- **Sharp repair**: `Papers.arxiv_2405_10146.multilevel_convergence_and_cost` and `Papers.arxiv_2405_10146.multilevel_convergence_and_cost_mlSampleCount` ([`MultilevelCost.lean`](Papers/arxiv_2405_10146/MultilevelCost.lean)) prove both the sharp two-sided equivalence `AsymptoticEquiv ... (fun ε ↦ ε ^ (-2 : ℝ) * (Real.logb 2 ε⁻¹) ^ 3)` and the one-sided polynomial domination `∀ δ > 0, AsymptoticLe ... (fun ε ↦ ε ^ (-(2 + δ)))`.

---

### 2. Lemma 11: Explicit vs. Implicit Form of the EKS Update (`ms.tex:589` vs. `ms.tex:116`)

- **Compiled source**: Example 4 (Equation (7), `ms.tex:116`) defines EKS via the implicit relation
  $$u_{n+1}^j = u_n^j + \tau_n C(\bm u_n, \mathcal{G}(\bm u_n))\Gamma^{-1}(y - \mathcal{G}(u_n^j)) - \tau_n C(\bm u_n)\Gamma_0^{-1}u_{n+1}^j + \sqrt{2\tau_n C(\bm u_n)}\,\xi_n^j.$$
  In Appendix A (Lemma 11, Equation (31), `ms.tex:589`), the text rewrites this as
  $$\Psi_n^g(u, \theta, \xi) = (I + \tau_n \theta^{(1)} \Gamma_0^{-1})^{-1}\bigl[u + \tau_n \theta^{(2)}\Gamma^{-1}(y - g(u))\bigr] + \sqrt{2\tau_n I^+(\theta^{(1)})}\,\xi.$$
- **Discrepancy**: Solving Equation (7) (`ms.tex:116`) algebraically for $u_{n+1}^j$ yields $(I + \tau_n \theta^{(1)} \Gamma_0^{-1})^{-1}$ multiplying all three terms including $\sqrt{2\tau_n I^+(\theta^{(1)})}\,\xi$, whereas Equation (31) (`ms.tex:589`) omits $(I + \tau_n \theta^{(1)} \Gamma_0^{-1})^{-1}$ from the stochastic noise term.
- **Lean separation witness (standard Lean axioms)**:
  - `Papers.arxiv_2405_10146.eksUpdate_ne_eksImplicitUpdate` ([`EksVerification.lean`](Papers/arxiv_2405_10146/EksVerification.lean)): proves in dimension `1` (`τ = 1`, `Γ = Γ₀ = 1`, `θ = (1, 0)`, `ξ = 1`) that `eksUpdate` (`ms.tex:589`) differs from `eksImplicitUpdate` (the unique solution to `eksImplicitEq`, `ms.tex:116`, via `eksImplicitEq_iff`).
- **Repair & coverage**: Both variants are formalized and verified under Assumption 2 (`isUpdateLipschitzOn_eksUpdate`, `isUpdateLipschitzOn_eksImplicitUpdate`) and end-to-end Theorems 1–2 (`eks_*` and `eksImplicit_*` in [`MethodInstantiations.lean`](Papers/arxiv_2405_10146/MethodInstantiations.lean)).

---

### 3. Lemma 11: Missing $I^+$ Projection in the EKS Regularizer (`ms.tex:589`)

- **Compiled source**: Lemma 11 (Equation (31), `ms.tex:589`) introduces the spectral positive-semidefinite projection $I^+$ inside $\sqrt{2\tau_n I^+(\theta^{(1)})}$ (per Remark 5, Equation (29), at `ms.tex:540–546`), while leaving unprojected $\theta^{(1)}$ inside $(I + \tau_n \theta^{(1)} \Gamma_0^{-1})^{-1}$.
- **Discrepancy**: Under the multilevel algorithm (Equation (13), `ms.tex:210`), $\theta_2^{(1)}$ in Assumption 2 is only required to lie in an $L^r$-ball around $\theta_0^{(1)} = \mathbb{C}[\bar u_n]$ and need not be positive semidefinite pointwise. Without $I^+$, rare negative fluctuations of $\theta_2^{(1)}$ in an arbitrarily small $L^r$-neighborhood of $I$ can approach $-(\tau_n^{-1}\Gamma_0)$ and blow up $(I + \tau_n \theta_2^{(1)}\Gamma_0^{-1})^{-1}$ in $L^2$.
- **Lean counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2405_10146.exists_unprojected_eks_not_isUpdateLipschitzOn` ([`EksVerification.lean`](Papers/arxiv_2405_10146/EksVerification.lean)): proves that `eksUnprojUpdate` (the literal formula at `ms.tex:589` without $I^+$ in the inverse factor) fails `IsUpdateLipschitzOn` over `eksPosDefPred 1` even in dimension `1` with `N = 1`, `τ = 1`, `Γ = Γ₀ = 1`, and the zero forward model.
- **Repair**: `eksRegularizer` ([`EksVerification.lean`](Papers/arxiv_2405_10146/EksVerification.lean)) replaces $\theta^{(1)}$ by $I^+(\theta^{(1)})$ inside $(I + \tau_n I^+(\theta^{(1)})\Gamma_0^{-1})^{-1}$, matching Remark 5 and restoring `IsUpdateLipschitzOn`.

---

### 4. Lemma 11: Operator-Norm Bound for $(I + \tau_n \theta^{(1)} \Gamma_0^{-1})^{-1}$ (`ms.tex:598–601`)

- **Compiled source**: In the proof of Lemma 11 (`ms.tex:598–601`), the text simplifies the middle term using the assertion $\lvert (I + \tau_n \theta_2^1 \Gamma_0^{-1})^{-1} \rvert \le 1$ and treats $\tau_n \theta_i^{(1)} \Gamma_0^{-1}$ as positive semidefinite.
- **Discrepancy**: Even when $P \succeq 0$ and $\Gamma_0 \succ 0$, non-commutativity prevents $P\Gamma_0^{-1}$ from being symmetric or positive semidefinite in general, and the Euclidean operator norm $\lVert (I + P\Gamma_0^{-1})^{-1} \rVert$ can strictly exceed $1$ already for $2 \times 2$ matrices.
- **Lean counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2405_10146.exists_posSemidef_posDef_one_add_mul_inv_norm_gt_one_fin_two` ([`SqrtPerturbation.lean`](Papers/arxiv_2405_10146/SqrtPerturbation.lean)) and `Papers.arxiv_2405_10146.eksRegularizer_non_contraction_fin_two` ([`EksVerification.lean`](Papers/arxiv_2405_10146/EksVerification.lean)): construct explicit $2 \times 2$ matrices $P \succeq 0$ and $\Gamma_0 \succ 0$ with $1 < \lVert (I + P\Gamma_0^{-1})^{-1} \rVert = \lVert \mathrm{eksRegularizer}\; 1\; \Gamma_0\; P \rVert$.
- **Repair**: Conjugating by $\sqrt{\Gamma_0}$ converts $I + \tau P \Gamma_0^{-1}$ to $\sqrt{\Gamma_0}\,(I + \tau \Gamma_0^{-1/2} P \Gamma_0^{-1/2})\,(\sqrt{\Gamma_0})^{-1}$ with symmetric PSD inner term, yielding the uniform operator-norm bound $\lVert \sqrt{\Gamma_0} \rVert \lVert (\sqrt{\Gamma_0})^{-1} \rVert$ (`l2_opNorm_inv_one_add_smul_mul_inv_le` and `l2_opNorm_inv_one_add_smul_mul_inv_sub_le` in [`SqrtPerturbation.lean`](Papers/arxiv_2405_10146/SqrtPerturbation.lean)).

---

### 5. Minor Sign and Initial-Step Notes in Appendix A (`ms.tex:573`, `ms.tex:583`)

- **DEnKF proof sign typo (Lemma 9, `ms.tex:573`)**: The middle norm in the display at `ms.tex:573` prints $y_{n+1} - H/2(g_2(u_2) - \theta_2^{(1)})$, whereas Equation (3) (`ms.tex:90`) and `ms.tex:571` give $y_{n+1} - \tfrac{1}{2}H(g + \theta^{(1)})$ with a $+$ sign on $\theta_2^{(1)}$. Formalized with the exact $+$ sign in `denkfUpdate`, `denkfUpdate_eq_denkfFilterForm`, and `isUpdateLipschitz_denkfUpdate` ([`MethodVerification.lean`](Papers/arxiv_2405_10146/MethodVerification.lean)).
- **EKS covariance lower bound at $n = 0$ (Lemma 11, `ms.tex:583`)**: Lemma 11 states $\mathbb{C}[\bar u_n] \succeq \mu I$ for all $n > 0$ (`0 < n < N`), while applying Lemma 10 at step $n = 0$ also requires $\mathbb{C}[\bar u_0] \succ 0$. Because any null vector of $\mathbb{C}[\bar u_0]$ annihilates the cross-covariance $\mathbb{C}[\bar u_0, \mathcal{G}(\bar u_0)]$, leaves $(I + \tau_0 \mathbb{C}[\bar u_0]\Gamma_0^{-1})^{-1}$ invariant on the left, and annihilates $\sqrt{2\tau_0 \mathbb{C}[\bar u_0]}$, $\mathbb{C}[\bar u_1] \succ 0$ forces $\mathbb{C}[\bar u_0] \succ 0$. Hence, whenever `1 < N` (so that $n = 1$ lies in the range $0 < n < N$), the stated $0 < n < N$ hypothesis yields a uniform positive lower bound $\mu' > 0$ across all $n < N$ (`crossCovMatrix_eksUpdate_posDef_imp`, `crossCovMatrix_eksImplicitUpdate_posDef_imp`, `eks_meanField_forall_sub_smul_posSemidef`, and `eksImplicitUpdate_meanField_forall_sub_smul_posSemidef` in [`EksVerification.lean`](Papers/arxiv_2405_10146/EksVerification.lean)).

---

### 6. Explicit Side Conditions for Cost Lower Bounds and EKS Horizon

- **Two-sided cost lower bounds in Theorems 1–2 (`IsModelHierarchyCostLower` and `0 < N`)**: Assumption 1(iv) specifies only an upper bound $\mathrm{Cost}(\mathcal{G}_\ell) \le c_{g,4} 2^{\gamma\ell}$, which suffices for all one-sided cost upper bounds (`mlAlgorithmCost_asymptoticLe_rpow_neg_two_add`, `slAlgorithmCost_asymptoticLe`). Establishing the matching lower bound in the two-sided asymptotic equivalence $\mathrm{Cost} \eqsim \cdots$ of Theorems 1 and 2 additionally requires a matching lower cost scaling hypothesis `IsModelHierarchyCostLower` ($\mathrm{Cost}(\mathcal{G}_\ell) \ge c_{\mathrm{low}} 2^{\gamma\ell}$) and a positive time horizon `0 < N` (so that at least one forward-model step is performed). Both conditions are stated explicitly in the two-sided cost theorems (`MultilevelCost.lean`, `SingleLevelConvergence.lean`, and `MethodInstantiations.lean`), while the corresponding upper bounds hold without them.
- **Horizon condition `1 < N` in EKS instantiations**: As noted in Item 5, Lemma 11's covariance lower bound is assumed for `0 < n < N`; propagating strict positive definiteness backward from `n = 1` to `n = 0` requires `1 < N` so that `n = 1` is non-vacuous. The end-to-end EKS instantiations in [`MethodInstantiations.lean`](Papers/arxiv_2405_10146/MethodInstantiations.lean) therefore include the explicit horizon hypothesis `1 < N`.
