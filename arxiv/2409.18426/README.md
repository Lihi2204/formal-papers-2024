# Dual Cone Gradient Descent for Training Physics-Informed Neural Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Youngsik Hwang and Dong-Young Lim, *Dual Cone Gradient Descent for Training Physics-Informed Neural Networks* (`arXiv:2409.18426v2`), anchored to the compiled LaTeX source `main_neurips.tex`.

## Formalization Notes

All citations below refer to the compiled LaTeX source `main_neurips.tex` (`arXiv:2409.18426v2`). Every item is backed by compiling Lean counterexamples on canonical inner product spaces (`EuclideanSpace ℝ (Fin 2)` and general `E`) in [DualCone.lean](Papers/arxiv_2409_18426/DualCone.lean), [Unification.lean](Papers/arxiv_2409_18426/Unification.lean), [Convergence.lean](Papers/arxiv_2409_18426/Convergence.lean), and [Witnesses.lean](Papers/arxiv_2409_18426/Witnesses.lean), together with its repaired formal statement.

---

### 1. Definition of Pareto optimality (Definition 4.4, Section 4.2, lines 415–418)

- **Note**: Definition 4.4 states that $\theta \in \mathbb{R}^d$ is Pareto-optimal if there does not exist $\theta' \in \mathbb{R}^d$ such that $\mathcal{L}_r(\theta') \le \mathcal{L}_r(\theta)$ and $\mathcal{L}_b(\theta') \le \mathcal{L}_b(\theta)$, omitting the standard requirement that at least one inequality be strict ($\mathcal{L}_r(\theta') < \mathcal{L}_r(\theta)$ or $\mathcal{L}_b(\theta') < \mathcal{L}_b(\theta)$). Taking $\theta' = \theta$ makes the literal condition false for every pair $(\mathcal{L}_r, \mathcal{L}_b)$ and every $\theta$.
- **Compiling Lean counterexamples**:
  - `not_forall_le_and_le_of_refl` in [DualCone.lean](Papers/arxiv_2409_18426/DualCone.lean): proves `¬ (¬ ∃ θ', L_r θ' ≤ L_r θ ∧ L_b θ' ≤ L_b θ)` for arbitrary `L_r`, `L_b`, and `θ`.
  - `exists_paretoOptimal_literal_vacuous` in [Witnesses.lean](Papers/arxiv_2409_18426/Witnesses.lean): on `L_r(x, y) = x^2 + y^2` and `L_b(x, y) = (x - 1)^2 + y^2`, proves that `(0, 0)` is genuinely Pareto-optimal (`IsParetoOptimal L_r L_b 0`) while failing the literal non-strict wording.
- **Amended formalization**: `IsParetoOptimal` in [DualCone.lean](Papers/arxiv_2409_18426/DualCone.lean) uses the standard strict-improvement condition via `Multiobjective.IsEfficient Set.univ`.

---

### 2. Nonconvex convergence rate (Theorem 4.5 and Eq. (4), Section 4.2, lines 428–440; Appendix A, lines 1052–1065 and 1179–1181)

- **Source discrepancies**:
  1. In Appendix A (lines 1052–1053), the bound $-\frac{\lambda}{2} \langle \nabla \mathcal{L}(\theta_t), g_t^{\mathrm{dual}} \rangle \le -\frac{\lambda M}{2} \|\nabla \mathcal{L}(\theta_t)\|^2$ applies Cauchy–Schwarz in the reversed direction ($\langle u, v \rangle \le \|u\|\|v\|$, not $\ge$) and treats Condition (ii) ($\|g_t^{\mathrm{dual}}\| \ge M \|\nabla \mathcal{L}(\theta_t)\|$) as linear rather than quadratic in $M$. Under Conditions (i) and (ii), $2\langle \nabla \mathcal{L}(\theta_t), g_t^{\mathrm{dual}} \rangle \ge \|g_t^{\mathrm{dual}}\|^2 \ge M^2 \|\nabla \mathcal{L}(\theta_t)\|^2$, yielding the tight ergodic rate $\frac{4(\mathcal{L}(\theta_0) - \inf \mathcal{L})}{\lambda M^2 (T+1)}$ rather than $\frac{2(\mathcal{L}(\theta_0) - \mathcal{L}(\theta^*))}{\lambda M (T+1)}$ in Eq. (4) (line 438). By the same factor, the Remark on decaying thresholds $\alpha_t = \mathcal{O}(t^{-\gamma})$ (line 1180) gives $\mathcal{O}(T^{-(1 - 2\gamma)})$ for $0 \le \gamma < 1/2$ rather than $\mathcal{O}(T^{-(1 - \gamma)})$ for $0 \le \gamma < 1$.
  2. Line 428 writes $\theta^* := \inf_{\theta \in \mathbb{R}^d} \mathcal{L}(\theta) > -\infty$ and line 438 writes $\mathcal{L}(\theta^*)$, conflating the infimum $\inf \mathcal{L}$ with an attained minimizer $\theta^* \in \mathbb{R}^d$ even though smooth globally Lipschitz-gradient functions bounded below need not attain their infimum.
- **Compiling Lean counterexamples**:
  - `exists_counterexample_paper_thm_4_5` in [Convergence.lean](Papers/arxiv_2409_18426/Convergence.lean): explicit differentiable quadratic pair on `EuclideanSpace ℝ (Fin 2)` with global $1$-Lipschitz gradient, $\lambda = 1/2$, $M = 10/13$, $T = 3$, and $g_t^{\mathrm{dual}} \in \mathbf{K}_t^*$ violating the literal $2 / (\lambda M (T+1))$ bound.
  - `exists_counterexample_paper_thm_4_5_subConeG` in [Witnesses.lean](Papers/arxiv_2409_18426/Witnesses.lean): quadratic nonnegative pair $L_r(x, y) = \frac{1}{4} x^2 + \frac{1}{4}(y + \frac{1}{2})^2$, $L_b(x, y) = \frac{1}{4} x^2 + \frac{1}{4}(y - \frac{1}{2})^2$ with $L_{\mathrm{smooth}} = 1$, $\lambda = 1/2$, $M = 4/5$, $T = 3$, and `gDual t ∈ subConeG (∇ L_r (θ t)) (∇ L_b (θ t)) ⊆ dualCone` at every step $t \le T$, satisfying all hypotheses yet violating the literal $2 / (\lambda M (T + 1))$ bound.
  - `exists_nonattained_inf_smooth_loss` in [Witnesses.lean](Papers/arxiv_2409_18426/Witnesses.lean): smooth loss $L_r(x, y) = L_b(x, y) = \frac{1}{2} \log(1 + e^{-x_0})$ with global $1$-Lipschitz gradient and $\inf (L_r + L_b) = 0$ that is never attained.
- **Amended formalization**: `dcgd_ergodic_rate`, `dcgd_convergence_nonconvex`, `dcgd_weighted_sum_sq_varying`, and `dcgd_ergodic_rate_varying_bound` in [Convergence.lean](Papers/arxiv_2409_18426/Convergence.lean) formalize the sharp $4(\mathcal{L}(\theta_0) - \inf \mathcal{L}) / (\lambda M^2 (T+1))$ and varying-schedule bounds (with explicit $0 < \lambda$).

---

### 3. Inclusion of DCGD (Center) in $\mathbf{G}_t$ (Proposition 4.6, Section 4.3, lines 483–484; Appendix A, line 1084)

- **Note**: Proposition 4.6 asserts unconditionally that $g_t^{\mathrm{dual}} \in \mathbf{G}_t$ (`subConeG`), and its proof at line 1084 divides by $1 - \cos(\phi_t)$. Whenever $\nabla \mathcal{L}_r(\theta_t)$ and $\nabla \mathcal{L}_b(\theta_t)$ are nonzero and positively collinear ($\phi_t = 0$), both orthogonal projections $\nabla_t \mathcal{L}_{\|\nabla \mathcal{L}_r^\perp}$ and $\nabla_t \mathcal{L}_{\|\nabla \mathcal{L}_b^\perp}$ vanish, so $\mathbf{G}_t = \{0\}$, whereas `dcgdCenterDir` equals $\nabla \mathcal{L}_r(\theta_t) + \nabla \mathcal{L}_b(\theta_t) \ne 0$.
- **Compiling Lean counterexamples**:
  - `exists_dcgdCenterDir_notMem_subConeG` in [DualCone.lean](Papers/arxiv_2409_18426/DualCone.lean): holds over every nontrivial real inner product space `E`.
  - `exists_differentiable_dcgdCenterDir_notMem_subConeG` in [Witnesses.lean](Papers/arxiv_2409_18426/Witnesses.lean): realized on differentiable quadratic losses $L_r = L_b = \frac{1}{2}\|\theta\|^2$ at $\theta = e_0$, where both gradients are nonzero.
- **Amended formalization**: `dcgdCenterDir_mem_subConeG` (requiring `angle gR gB ≠ 0`) and the exact equivalence `dcgdCenterDir_mem_subConeG_iff` in [DualCone.lean](Papers/arxiv_2409_18426/DualCone.lean), together with unconditional dual-cone membership `dcgdCenterDir_mem_dualCone` (`∈ K_t^*`).

---

### 4. Algorithm 2 (`DCGD (Projection)`) pseudocode (Appendix E, lines 1851–1858)

- **Note**: Relative to Section 4.3 (line 471) and the DCGD (Projection) formula in Appendix E (lines 1816–1823), the `IF`/`ELSIF` guards in Algorithm 2 invert $\in \mathbf{K}^*$ and $\notin \mathbf{K}^*$: line 1851 returns $g_t^{\mathrm{dual}} = \nabla \mathcal{L}(\theta_t)$ when $\nabla \mathcal{L}(\theta_t) \notin \mathbf{K}^*$, while lines 1853 and 1855 test $\nabla \mathcal{L}(\theta_t) \in \mathbf{K}^* \land \langle \nabla \mathcal{L}(\theta_t), \nabla \mathcal{L}_{r/b}(\theta_t) \rangle < 0$ (both unsatisfiable by definition of $\mathbf{K}^*$), and the loop omits the parameter update $\theta_t = \theta_{t-1} - \lambda g_t^{\mathrm{dual}}$. Consequently, the literal Algorithm 2 selection always returns $\nabla \mathcal{L}(\theta_t)$, leaving $g_t^{\mathrm{dual}} \notin \mathbf{K}^*$ whenever $\nabla \mathcal{L}(\theta_t) \notin \mathbf{K}^*$.
- **Compiling Lean counterexamples**: `algProjPseudocodeDir`, `not_mem_dualCone_and_inner_left_neg`, `not_mem_dualCone_and_inner_right_neg`, `algProjPseudocodeDir_eq_add`, and `exists_algProjPseudocodeDir_notMem_dualCone` in [Witnesses.lean](Papers/arxiv_2409_18426/Witnesses.lean).
- **Amended formalization**: `dcgdProjDir`, `dcgdProjDir_mem_dualCone` in [DualCone.lean](Papers/arxiv_2409_18426/DualCone.lean), and `dcgdProjRollout` in [Convergence.lean](Papers/arxiv_2409_18426/Convergence.lean).

---

### 5. Convergence thresholds and proof inequalities (Corollary 4.7, Section 4.3; Appendix A, lines 1097–1131; Appendix E, line 1839)

- **Source discrepancies**:
  1. Line 1097 states "we assume $\alpha \ge 0$ is fixed" and takes $M = \cos(\pi/2 - \alpha)$ ($\frac{1}{2}\cos(\pi/2 - \alpha)$ for Average, $\cos((\pi - \alpha)/2)$ for Center). At $\alpha = 0$, all three constants vanish ($M = 0$), failing $M > 0$ in Theorem 4.5, and no uniform $M > 0$ holds over all $\phi_t < \pi$ as $\phi_t \to \pi^-$.
  2. Prose at lines 1097 and 1839 states the stopping condition as $|\cos(\phi_t) - \pi| < \alpha$ (with $\alpha = 10^{-8}$ in experiments). Because $|\cos(\phi_t) - \pi| \ge \pi - 1 > 2.14$, that inequality is never satisfied for $\alpha \le \pi - 1$ (Algorithms 2–4 at lines 1847, 1869, 1891 correctly check $\pi - \alpha < \phi_t \le \pi$).
  3. Line 1124 asserts equality $\psi_t = \phi_t - \pi/2$ for the angle $\psi_t$ between $\nabla_t \mathcal{L}_{\|\mathcal{L}_b^\perp}$ and $\nabla \mathcal{L}(\theta_t)$, whereas only $\psi_t \le \phi_t - \pi/2$ holds in general (strict when $\nabla \mathcal{L}_r(\theta_t), \nabla \mathcal{L}_b(\theta_t) \ne 0$). Line 1107 also drops the factor $2$ on the right-hand side of $\|2\nabla_t \mathcal{L}_{\|\mathcal{L}_r^\perp} - \nabla \mathcal{L}(\theta_t)\|^2$, and line 1110 writes $c_1 = 0, c_2 = 0$ as a typo for $c_1 = 0, c_2 = 1$.
- **Compiling Lean counterexamples** in [Witnesses.lean](Papers/arxiv_2409_18426/Witnesses.lean):
  - `cor_convergence_algorithm_sharpness_alpha_zero`: for every $M > 0$, constructs $g_R, g_B \in \mathbb{R}^2$ with $g_R \ne 0$, $g_B \ne 0$, $g_R + g_B \ne 0$, $\phi < \pi$, and $\|g^{\mathrm{dual}}\| < M \|g_R + g_B\|$ simultaneously for `dcgdProjDir`, `dcgdAvgDir`, and `dcgdCenterDir`.
  - `not_abs_cos_sub_pi_lt`: proves $\forall \phi\ \alpha,\ \alpha \le \pi - 1 \to \neg (|\cos \phi - \pi| < \alpha)$.
  - `exists_proj_angle_lt_phi_sub_half_pi`: exhibits $g_R = (-2, 2), g_B = (1, 0)$ with $\langle g_R + g_B, g_B \rangle < 0$ and $\psi_t < \phi_t - \pi/2$ strictly.
- **Amended formalization**: `norm_perpProj_eq_norm_mul_sin_angle`, `norm_dcgdProjDir_ge`, `norm_dcgdAvgDir_ge`, `norm_dcgdCenterDir_ge`, `IsDCGDStopCond`, and the `0 < alpha ≤ Real.pi / 2` finite-horizon convergence theorems `dcgdProjRollout_convergence_nonconvex`, `dcgdAvgRollout_convergence_nonconvex`, `dcgdCenterRollout_convergence_nonconvex` (alongside zero-threshold cluster-point stationarity `dcgd*Rollout_clusterPt_isParetoStationary`) in [Convergence.lean](Papers/arxiv_2409_18426/Convergence.lean).

---

### 6. PCGrad versus DCGD (Average) under conflicting gradients (Appendix B, Item 2, lines 1200–1202)

- **Note**: Appendix B Item 2 states that PCGrad uses the same update direction as DCGD (Average) whenever $\langle \nabla \mathcal{L}_r(\theta_t), \nabla \mathcal{L}_b(\theta_t) \rangle < 0$. When the gradients conflict ($\langle g_R, g_B \rangle < 0$) while still satisfying the dual-cone condition $g_R + g_B \in \mathbf{K}_t^*$ (regime (ii) of Theorem 4.2), DCGD (Average) takes $g_R + g_B$ whereas PCGrad takes $\frac{1}{2}(g_{B \| g_R^\perp} + g_{R \| g_B^\perp})$, and these two vectors need not even be scalar multiples of one another.
- **Compiling Lean counterexamples**: `exists_areConflicting_not_collinear_pcGradDir_dcgdAvgDir` and `unification_conflicting_inside_dualCone_witness` (`gR = (26, 0)`, `gB = (-24, 7)`) in [Unification.lean](Papers/arxiv_2409_18426/Unification.lean).
- **Amended formalization**: `pcGradDir_mem_dualCone`, `pcGradDir_eq_dcgdAvgDir_of_notMem_dualCone` (adding $g_R + g_B \notin \mathbf{K}_t^*$), and `pcGradDir_eq_dcgdAvgDir_of_nonneg_inner` in [Unification.lean](Papers/arxiv_2409_18426/Unification.lean).

## Source & Attribution

- **Title**: *Dual Cone Gradient Descent for Training Physics-Informed Neural Networks*
- **Author(s)**: Youngsik Hwang, Dong-Young Lim
- **Copyright**: Copyright © 2024 Youngsik Hwang, Dong-Young Lim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.18426 (`arXiv:2409.18426v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: All definitions, geometric theorems, update rules, nonconvex convergence analysis, algorithmic rollouts, and multi-task learning unifications across Sections 2–4 and Appendices A, B, and E, together with explicit analytic witnesses for the 2D Helmholtz PINN benchmark (Appendix C.3), a nonlinear hyperbolic-tangent PINN, and the Appendix C.2 toy example.
- **Excluded experimental scope**: Empirical deep-learning runs, training loss trajectories, and reported relative $L^2$-error benchmark tables in Section 5, Appendix C.1, Appendix C.4, and Appendix D are computational experiments and are not formalized.
- **Source statement repairs**: Several source definitions, convergence bounds, stopping conditions, and pseudocode branches require minor repairs to hold as stated; see `## Formalization Notes` for exact details, compiling counterexamples, and amended statements.

## Source Mapping

| Source Location (`arXiv:2409.18426v2`) | Description | Lean Declarations | Module |
|:--- |:--- |:--- |:--- |
| Sec. 2 (Eqs. (1)–(2)) | Empirical PINN MSE losses and gradient sum | `pinnMeanSqLoss`, `pinnTotalLoss`, `gradient_pinnMeanSqLoss`, `gradient_pinnTotalLoss_unit` | `DualCone.lean` |
| Sec. 3 | Conflicting gradients and angle characterization | `AreConflicting`, `areConflicting_iff_pi_div_two_lt_angle` | `DualCone.lean` |
| Sec. 4.1 (Definition 4.1, Theorem 4.2) | Dual cone $\mathbf{K}_t^*$ and dual-cone region criterion | `gradRayCone`, `dualCone`, `add_mem_dualCone_gradRayCone_iff`, `dual_cone_region_criterion` | `DualCone.lean` |
| Sec. 4.1 (Eq. (3), Proposition 4.3) | Orthogonal projection cone $\mathbf{G}_t \subseteq \mathbf{K}_t^*$ | `perpProj`, `subConeG`, `subConeG_subset_dualCone` | `DualCone.lean` |
| Sec. 4.2 (Definition 4.4) | Pareto optimality and Pareto stationarity | `biObj`, `IsParetoOptimal`, `IsParetoStationary`, `IsParetoOptimal.isParetoStationary`, `isParetoStationary_of_angle_eq_pi` | `DualCone.lean` |
| Sec. 4.1 & 4.2 (Algorithm 1, Theorem 4.5, Eq. (4)) | Base DCGD rollout and repaired $O(1/(\lambda M^2 (T+1)))$ convergence analysis | `dcgdBaseRollout`, `dcgd_one_step_descent_of_cond_one_two`, `dcgd_ergodic_rate`, `dcgd_convergence_nonconvex`, `dcgd_tendsto_grad_norm_zero`, `dcgd_clusterPt_isParetoStationary` | `Convergence.lean` |
| Sec. 4.3 (Eq. (5), Proposition 4.6, Corollary 4.7) | Projection, Average, Center rules, $\mathbf{G}_t$ / $\mathbf{K}_t^*$ membership, and convergence corollaries | `dcgdProjDir`, `dcgdAvgDir`, `dcgdCenterDir`, `dcgdCenterDir_mem_subConeG_iff`, `dcgdProjDir_mem_dualCone`, `dcgdAvgDir_mem_dualCone`, `dcgdCenterDir_mem_dualCone`, `dcgdProj_convergence_nonconvex`, `dcgdAvg_convergence_nonconvex`, `dcgdCenter_convergence_nonconvex` | `DualCone.lean`, `Convergence.lean` |
| App. A | Smoothness quadratic lemma and decaying-threshold analysis | `hasLipschitzGrad_of_lipschitz_grad`, `dcgd_weighted_sum_sq_varying`, `dcgd_ergodic_rate_varying_bound`, `norm_perpProj_eq_norm_mul_sin_angle`, `inner_perpProj_add_nonneg_of_inner_neg` | `Convergence.lean` |
| App. B | Unification of MGDA, PCGrad, and Nash-MTL inside $\mathbf{K}_t^*$ | `mgdaGrad`, `mgdaGrad_mem_dualCone`, `pcGradDir`, `pcGradDir_mem_dualCone`, `pcGradDir_eq_dcgdAvgDir_of_notMem_dualCone`, `IsNashMTLWeights`, `existsUnique_isNashMTLWeights`, `nashMTLGrad`, `nashMTLGrad_eq_smul_dcgdCenterDir`, `nashMTLGrad_mem_dualCone` | `Unification.lean` |
| App. C.2 | Two-objective toy landscape, lower bound, and conflicting gradients | `toyF1`, `toyF2`, `toyG1`, `toyG2`, `toyC1`, `toyC2`, `toyL1`, `toyL2`, `toyL0`, `bddBelow_range_toyL0`, `toy_example_neg_witness` | `Witnesses.lean` |
| App. C.3 | 2D Helmholtz PINN ($k=1, a_1=1, a_2=4$) & nonlinear `tanh` PINN witnesses | `helmholtzTarget`, `helmholtzLaplacian_add_sq_target`, `helmholtzLossR`, `helmholtzLossB`, `helmholtz_conflicting_witness`, `helmholtz_dcgd_convergence_and_summability`, `tanhNet`, `tanh_pinn_conflicting_witness` | `Witnesses.lean` |
| App. E (Algorithms 2–4, DCGD-Adam, and DCGD with loss balancing) | Stopped DCGD rollouts, DCGD-Adam, and DCGD with loss balancing | `IsDCGDStopCond`, `dcgdProjRollout`, `dcgdAvgRollout`, `dcgdCenterRollout`, `dcgdAdamGrad`, `dcgdAdamRollout`, `dcgdLossBalancingRollout`, `dcgdLossBalancing_dir_mem_dualCone` | `Convergence.lean` |

## Modules

- [DualCone.lean](Papers/arxiv_2409_18426/DualCone.lean): PINN MSE loss decomposition, dual cones and `gradRayCone`, Dual Cone Region Criterion, orthogonal complement cone `subConeG`, Pareto efficiency/criticality, and DCGD Projection/Average/Center directions over complete real inner product spaces.
- [Unification.lean](Papers/arxiv_2409_18426/Unification.lean): Formal proofs placing MGDA, PCGrad, and Nash-MTL updates inside `dualCone (gradRayCone gR gB)` and clarifying the exact relationship between PCGrad and DCGD (Average), as well as Nash-MTL and DCGD (Center).
- [Convergence.lean](Papers/arxiv_2409_18426/Convergence.lean): Nonconvex step-descent estimates, repaired convergence rates for constant and varying conflict-threshold schedules, cluster-point Pareto stationarity, and closed-loop rollouts including DCGD-Adam and loss-balanced DCGD.
- [Witnesses.lean](Papers/arxiv_2409_18426/Witnesses.lean): Intended-domain witnesses for the 2D Helmholtz PINN benchmark, a nonlinear `Real.tanh` PINN, and the Appendix C.2 toy example, alongside compiling counterexamples for every entry in `## Formalization Notes`.
- [../arxiv_2409_18426.lean](Papers/arxiv_2409_18426/): Top-level umbrella module exporting all submodules.
