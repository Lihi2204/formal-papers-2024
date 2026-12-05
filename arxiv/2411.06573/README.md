# Formalization of `arXiv:2411.06573v1`: An Energy-Based Self-Adaptive Learning Rate for Stochastic Gradient Descent

Lean 4 formalization of **Jiahao Zhang, Christian Moya, and Guang Lin**, *"An Energy-Based Self-Adaptive Learning Rate for Stochastic Gradient Descent: Enhancing Unconstrained Optimization with VAV method"* (`arXiv:2411.06573v1`, 2024).

## Scope

- **Source version**: `arXiv:2411.06573v1` (`arXiv_version.tex`).
- **Formalization notes repairs**: Four minor algebraic discrepancies in the appendix proofs of `arXiv:2411.06573v1` are corrected in the formalized constants (`sqrtObjSmoothConst`, `sgSavConvCF`, `sgSavConvCN`) and documented with compiling counterexamples in `## Formalization Notes`.

## Module & Declaration Map

| Source reference (`arXiv_version.tex`) | Lean module | Main declarations (`namespace Papers.arxiv_2411_06573`) |
|:--- |:--- |:--- |
| SG-SAV equations (Sec. 2, line 103), Appendix A update equations (lines 424–427) | [`EnergyDissipation.lean`](Papers/arxiv_2411_06573/EnergyDissipation.lean) | `IsSgSavStep`, `sgSavNextR`, `sgSavNextX`, `isSgSavStep_iff_eq`, `sgSavTrajX`, `sgSavTrajR` |
| Theorem 4.1 (line 218), Theorem A.1 (line 434) | [`EnergyDissipation.lean`](Papers/arxiv_2411_06573/EnergyDissipation.lean) | `sgSav_pathwise_energy_dissipation`, `sgSav_expected_energy_dissipation`, `sum_sgSav_energy_drop`, `sum_sgSav_step_norm_sq_le` |
| RSAV relaxation & quadratic solver (Sec. 2, lines 110–136) | [`EnergyDissipation.lean`](Papers/arxiv_2411_06573/EnergyDissipation.lean) | `rsavQuadA`, `rsavQuadB`, `rsavQuadC`, `rsavRelaxCoeff`, `rsavRelaxCoeff_mem_Icc`, `rsavQuad_eval_rsavRelaxCoeff_nonpos`, `rsavRelaxCoeff_le_of_quad_nonpos` |
| VAV / ERSAV equations (Sec. 2, line 141), Algorithm 1 (line 156), Remark A.2 (line 450) | [`EnergyDissipation.lean`](Papers/arxiv_2411_06573/EnergyDissipation.lean) | `vavStepRTilde`, `vavStepX`, `vavStepR`, `vav_energy_dissipation` |
| Theorem 4.3 (line 265), Theorem A.4 (line 580) | [`LowerBoundR.lean`](Papers/arxiv_2411_06573/LowerBoundR.lean) | `sqrtObj`, `sqrtObjGrad`, `sqrtObjSmoothConst`, `hasLipschitzGrad_sqrtObj`, `sgSavLowerBoundC1`, `sgSavLowerBoundC2`, `sgSavLowerBoundC3`, `sgSav_r_expectation_ge`, `sgSav_r_expectation_lower_bound` |
| Stage I surrogate bounds `C`, `D`, `E` and measurability (lines 481–538) | [`SurrogateStageOne.lean`](Papers/arxiv_2411_06573/SurrogateStageOne.lean) | `sgSavSurrogateRho`, `sgSav_sum_r_mul_grad_norm_sq_le`, `sgSav_sum_rho_sq_mul_grad_norm_sq_le`, `sgSav_sum_r_sq_mul_grad_norm_sq_le`, `sgSav_surrogate_error_step_le`, `sgSav_expected_surrogate_inner_eq` |
| Stage I expected weighted gradient-norm sum bound (lines 517–542) | [`Convergence.lean`](Papers/arxiv_2411_06573/Convergence.lean) | `sgSavConvCF`, `sgSavConvCF_pos`, `sgSav_sum_weighted_grad_norm_sq_le`, `sgSav_sum_weighted_grad_norm_sq_le_of_bounded_stochGrad` |
| Theorem 4.2 (line 237), Theorem A.3 (line 470) | [`HighProbConvergence.lean`](Papers/arxiv_2411_06573/HighProbConvergence.lean) | `sgSav_holder_grad_norm_rpow`, `sgSavConvCN`, `sgSav_convergence_prob_bound` |
| Intended-domain witness & formalization notes disproofs | [`WitnessesAndErrata.lean`](Papers/arxiv_2411_06573/WitnessesAndErrata.lean) | `sgSav_intended_domain_witness`, `erratum_smoothness_const_missing_L_counterexample`, `erratum_D_bound_missing_B_counterexample`, `erratum_unbounded_stochastic_grad_fourth_moment_counterexample`, `erratum_holder_first_vs_second_moment_counterexample` |

## Formalization Notes

The notes below record four algebraic discrepancies identified while formalizing **Jiahao Zhang, Christian Moya, and Guang Lin**, *"An Energy-Based Self-Adaptive Learning Rate for Stochastic Gradient Descent: Enhancing Unconstrained Optimization with VAV method"* (`arXiv:2411.06573v1`, `arXiv_version.tex`), together with the repaired expressions used in the Lean 4 formalization and compiling counterexamples in [`WitnessesAndErrata.lean`](Papers/arxiv_2411_06573/WitnessesAndErrata.lean).

---

### 1. Missing Lipschitz factor $L$ in the smoothness constant $L_F$ of $F(x) = \sqrt{f(x) + c}$

- **Location**: `arXiv:2411.06573v1`, Appendix A.3, proof of Theorem A.4, line 595.
- **Source statement**:
  $$\|\nabla F(x) - \nabla F(y)\| \le \frac{1}{2 F(x^*)} \left(1 + \frac{\gamma^2}{2 F(x^*)^2}\right) \|x - y\| =: L_F \|x - y\|.$$
- **Note**: In the preceding step,
  $$\|\nabla F(x) - \nabla F(y)\| \le \frac{\gamma}{2 F(x^*)} |F(y) - F(x)| + \frac{1}{2 F(x^*)} \|\nabla f(x) - \nabla f(y)\|,$$
  substituting $\|\nabla f(x) - \nabla f(y)\| \le L \|x - y\|$ (Assumption (A.6)) introduces the Lipschitz constant $L$ into the first term, so the valid smoothness constant is
  $$L_F = \frac{1}{2 \sqrt{a}} \left(L + \frac{\gamma^2}{2 a}\right).$$
- **Formalization & counterexample**: Amended in `sqrtObjSmoothConst` (`LowerBoundR.lean`). For $f(x) = (1 - \cos(100x))/100$ with $c = 1$, $a = 1$, $\gamma = 1$, and $L = 100$, the unscaled formula gives $L_F^{\text{paper}} = 3/4$, which is violated at $x = 0$, $y = \pi / 200$ (`erratum_smoothness_const_missing_L_counterexample` in `WitnessesAndErrata.lean`).

---

### 2. Missing factor $B / a$ in the Stage I bound for $D$

- **Location**: `arXiv:2411.06573v1`, Appendix A.2, proof of Theorem A.3, line 535.
- **Source statement**:
  $$D = \mathbb{E}\left[\sum_{t=0}^{T-1} r_{t+1} |\langle \nabla f_t - G_t, G_t \rangle|\right] \le \left(\mathbb{E}\left[\sum_{t=0}^{T-1} \|\nabla f_t - G_t\|^2\right]\right)^{1/2} \left(\mathbb{E}\left[\sum_{t=0}^{T-1} r_{t+1}^2 \|G_t\|^2\right]\right)^{1/2} \le \sqrt{T}\,\sigma_0 \sqrt{\frac{2(f_0 + c) B}{\eta}}.$$
- **Note**: The upper bound $E = \mathbb{E}[\sum_{t=0}^{T-1} \rho_t^2 \|G_t\|^2] \le \frac{2(f_0 + c) B}{a \eta}$ (line 532) bounds $\rho_t^2 = r_{t+1}^2 / (\tilde{f}_t + c)$, not $r_{t+1}^2$. Since $\tilde{f}_t + c \le B$ by Assumption (A.4), $r_{t+1}^2 = (\tilde{f}_t + c) \rho_t^2 \le B \rho_t^2$, giving
  $$\mathbb{E}\left[\sum_{t=0}^{T-1} r_{t+1}^2 \|G_t\|^2\right] \le B \cdot E \le \frac{2(f_0 + c) B^2}{a \eta}, \qquad D \le \sqrt{T}\,\sigma_0 \sqrt{\frac{2(f_0 + c) B^2}{a \eta}}.$$
- **Formalization & counterexample**: Amended in `sgSav_sum_r_sq_mul_grad_norm_sq_le` (`SurrogateStageOne.lean`) and `sgSavConvCF` (`Convergence.lean`). For $f_0 + c = 1/8 = a = B$, $\eta = 1$, $T = 1$, and $G_0 = 1/2$, one SG-SAV step yields $\rho_0^2 \|G_0\|^2 = 1 / 16 > 1 / 32 = 2(f_0 + c) B / \eta$, whereas $r_1^2 \|G_0\|^2 = 1 / 128 \le 1 / 4 = 2(f_0 + c) B^2 / (a \eta)$ (`erratum_D_bound_missing_B_counterexample` in `WitnessesAndErrata.lean`).

---

### 3. Fourth-moment / bounded-norm integrability for the Stage I cross-term

- **Location**: `arXiv:2411.06573v1`, Section 4 Assumption (A.3) (line 230) and Appendix A.2 lines 503–536.
- **Source statement**: Line 503 bounds
  $$|\eta(\rho_{t-1} - \rho_t) \langle \nabla f(x_t), G_t \rangle| \le \frac{\eta \gamma^2}{\sqrt{a}} (r_t - r_{t+1}) + \frac{2\eta}{\sqrt{a}} r_{t+1} \|G_t\|^2 + \frac{2\eta}{\sqrt{a}} r_{t+1} |\langle \nabla f(x_t) - G_t, G_t \rangle|$$
  under Assumption (A.3) ($\mathbb{E}[\|G_t - \nabla f(x_t)\|^2] \le \sigma_0^2$), and line 535 applies Cauchy–Schwarz to $\mathbb{E}[\sum_{t=0}^{T-1} r_{t+1} |\langle \nabla f_t - G_t, G_t \rangle|]$.
- **Note**: In line 503, the paper bounds $|\eta(\rho_{t-1} - \rho_t) \langle \nabla f(x_t), G_t \rangle|$ using $\|\nabla f(x_t)\| \|G_t\| \le \gamma^2$, which requires $\|G_t\| \le \gamma$ (`sgSav_sum_weighted_grad_norm_sq_le_of_bounded_stochGrad` in `Convergence.lean`). Under Assumption (A.3) ($\mathbb{E}[\|G_t - \nabla f(x_t)\|^2] \le \sigma_0^2$) alone, Assumption (A.3) does not uniformly bound fourth moments $\mathbb{E}[\|G_t\|^4]$ or $\|G_t\| \le \gamma$; instead, writing $\|G_t\| \le \gamma + \|G_t - \nabla f(x_t)\|$ yields the additional telescoping variance cross-term $(\eta \gamma / \sqrt{a}) \sqrt{B T}\,\sigma_0$ in `sgSavConvCF` and `sgSav_sum_weighted_grad_norm_sq_le` (`Convergence.lean`).
- **Formalization & counterexample**: Both theorems (`sgSav_sum_weighted_grad_norm_sq_le` under Assumption (A.3) and `sgSav_sum_weighted_grad_norm_sq_le_of_bounded_stochGrad` under `hgBound`) are formalized in `Convergence.lean`, and `erratum_unbounded_stochastic_grad_fourth_moment_counterexample` in `WitnessesAndErrata.lean` constructs zero-mean, unit-variance three-point distributions with fourth moment $m^2 \to \infty$.

---

### 4. Moment exponent on $1 / r_T$ in the Stage II Hölder $(3/2, 3)$ inequality

- **Location**: `arXiv:2411.06573v1`, Theorem 4.2 (lines 240, 247) and Theorem A.3 (lines 555, 560, 564).
- **Source statement**:
  $$\mathbb{E}\left[r_t \|\nabla f(x_t)\|^2\right] \ge \frac{\left(\mathbb{E}\|\nabla f(x_t)\|^{4/3}\right)^{3/2}}{\left(\mathbb{E}[1/r_t^{2/3}]\right)^{3/2}} \ge \frac{\left(\mathbb{E}\|\nabla f(x_t)\|^{4/3}\right)^{3/2}}{\mathbb{E}[1/r_T]}, \qquad C_N = \left(\frac{\sqrt{B}}{T} \mathbb{E}\left[\frac{1}{r_T}\right]\right) C_F.$$
- **Note**: With $X = (r_t \|\nabla f(x_t)\|^2)^{2/3}$ and $Y = (1/r_t)^{2/3}$ (line 551), Hölder's inequality with conjugate exponents $(3/2, 3)$ gives
  $$\mathbb{E}[|X Y|] \le \left(\mathbb{E}[|X|^{3/2}]\right)^{2/3} \left(\mathbb{E}[|Y|^3]\right)^{1/3} = \left(\mathbb{E}\left[r_t \|\nabla f(x_t)\|^2\right]\right)^{2/3} \left(\mathbb{E}\left[\frac{1}{r_t^2}\right]\right)^{1/3}.$$
  Raising both sides to the $3/2$ power yields $(\mathbb{E}[1 / r_t^2])^{1/2} \le (\mathbb{E}[1 / r_T^2])^{1/2}$, rather than $\mathbb{E}[1 / r_T]$. By Jensen's inequality for $u \mapsto u^2$, $\mathbb{E}[1 / r_T] \le (\mathbb{E}[1 / r_T^2])^{1/2}$, with strict inequality whenever $r_T$ is non-degenerate.
- **Formalization & counterexample**: Amended in `sgSav_holder_grad_norm_rpow`, `sgSavConvCN`, and `sgSav_convergence_prob_bound` (`HighProbConvergence.lean`), with `C_N = (\sqrt{B} / T) (\mathbb{E}[1 / r_T^2])^{1/2} C_F`. For $r_T \in \{1, 1/8\}$ with equal probability $1/2$ and $\|\nabla f(x_t)\| = 1 / r_T$, $\mathbb{E}[r_t \|\nabla f(x_t)\|^2] \cdot \mathbb{E}[1/r_T] = 81 / 4 < (17 / 2)^{3/2} = (\mathbb{E}[\|\nabla f(x_t)\|^{4/3}])^{3/2} \le (9/2)\sqrt{65/2}$ (`erratum_holder_first_vs_second_moment_counterexample` in `WitnessesAndErrata.lean`).

## Source & Attribution

- **Title**: *An Energy-Based Self-Adaptive Learning Rate for Stochastic Gradient Descent: Enhancing Unconstrained Optimization with VAV method*
- **Authors**: Jiahao Zhang, Christian Moya, Guang Lin
- **Source**: `arXiv:2411.06573v1` (<https://arxiv.org/abs/2411.06573>)
- **Copyright**: Copyright (c) 2024 the author(s).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty disclaimer**: Provided as-is without warranties of any kind (see Section 5 of the CC BY 4.0 legal code).
- **Modifications**: Mathematical definitions, theorem statements, and proofs have been translated and formalized in Lean 4, with minor algebraic corrections documented in `## Formalization Notes`. No endorsement by the original authors is implied.
