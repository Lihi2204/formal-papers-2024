# Learning Gaussian Multi-Index Models with Gradient Flow (`arXiv:2411.08798v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical framework and results of Şimşek–Bendjeddou–Hsu (`arXiv:2411.08798v2`). Every declaration in this paper formalization lives inside `namespace Papers.arxiv_2411_08798`, with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Learning Gaussian Multi-Index Models with Gradient Flow: Time Complexity and Directional Convergence*
- **Author(s)**: Berfin Şimşek, Amire Bendjeddou, Daniel Hsu
- **Copyright**: Copyright © 2025 Berfin Şimşek, Amire Bendjeddou, Daniel Hsu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.08798 (`arXiv:2411.08798v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Exact source pinned**: `aistats.tex` (`arXiv:2411.08798v2`, `\end{document}` at line 1178).
- **Formalized scope**: All compiled definitions, lemmas, propositions, theorems, and analytical remarks in Section 1, Sections 2.1–2.3, Section 3, Appendix A, Appendix B, and Appendix C (incorporating the six repaired statement discrepancies and boundary notes documented in [Formalization Notes](#formalization-notes)), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external pillars or unproved hypotheses.
- **Outside scope**: Informal qualitative discussion (Section 4) and empirical numerical simulation plots (Section 5 and Appendix D, Figures 1–5).
- **Shared library carrier**: The paper-independent Hermite dual-activation API (`normHermiteCoeff`, `dualActivation`, Gaussian correlation integral identity, and power-series differentiation) resides in [`PaperLib/Probability/Distributions/DualActivation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/DualActivation.lean), built on upstream `Mathlib` and `TauCeti` Gaussian/sphere carriers.

## Modules & Main Results

| Module | Source correspondence (`aistats.tex`) | Key declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2411_08798/Defs.lean) | Sec. 1.1–1.2 (`prob:multi-neuron`, `prob:single-neuron`, `eq:corr-loss`, `ass:inf-exp`–`ass:equi-frame`) | `projVec`, `indexMatrix`, `corrCoeff`, `HasInformationExponent`, `singleNeuronLoss`, `multiNeuronLoss`, `dualLoss`, `dualSphereLoss`, `IsSphericalGradientFlow`, `IsProjectedLossODE`, `IsProjectedCorrODE`, `ellipsoidDomain`, `IsEquiangularFrame`, `exists_joint_assumptions_witness` |
| [`Reparameterization.lean`](Papers/arxiv_2411_08798/Reparameterization.lean) | Sec. 1.2 (`lem:projection`), App. A (`eq:loss-exp`, `lem:projection-app`, `lem:eigenvalue-equality`), App. B preamble (`eq:ODE`, `eq:dot-prods-nonnneg`) | `singleNeuronLoss_eq_dualSphereLoss`, `sphereProj_gradient_singleNeuronLoss_eq`, `isSphericalFixedPoint_singleNeuronLoss_iff`, `isSphericalGradientFlow_singleNeuronLoss_iff`, `dualLoss_eq_tsum_corrCoeff`, `gradient_dualLoss_apply`, `gradient_dualSphereLoss_eq_indexMatrix_mulVec`, `norm_eq_one_of_isSphericalGradientFlow`, `lem_projection`, `isProjectedCorrODE_of_isSphericalGradientFlow`, `projVec_mem_ellipsoidDomain`, `exists_unit_projVec_eq_of_mem_ellipsoidDomain`, `equiangular_gram_posDef`, `lem_eigenvalue_equality`, `pos_quadrant_invariant` |
| [`TimeComplexity.lean`](Papers/arxiv_2411_08798/TimeComplexity.lean) | Sec. 2.1 (`thm:time-complexity`), App. B.1 (`thm:time-complexity-app`, `eq:hoelder-l2`, `eq:l2-matrix-norm`, `eq:s2-sum`) | `ellipsoidNormSq`, `eq_hoelder_l2`, `eq_l2_matrix_norm`, `hasDerivWithinAt_ellipsoidNormSq`, `deriv_ellipsoidNormSq_bounds`, `time_complexity_p_ge_3`, `time_complexity_p_eq_2`, `time_complexity_isTheta_p_ge_3`, `time_complexity_isTheta_p_eq_2`, `l2_time_complexity_isTheta_p_ge_3`, `l2_time_complexity_isTheta_p_eq_2`, `spherical_time_complexity_isTheta_p_ge_3`, `spherical_time_complexity_isTheta_p_eq_2` |
| [`TensorFixedPoints.lean`](Papers/arxiv_2411_08798/TensorFixedPoints.lean) | Sec. 2.2 (`prop:fixed-points`, lines 312–336) | `dualSphereLoss_normHermite_apply`, `hasGradientAt_dualSphereLoss_normHermite`, `prop_fixed_points`, `orth_tensor_eigenvectors_complete`, `ncard_pos_orth_tensor_eigenvectors_odd`, `ncard_sphericalFixedPoints_span_odd`, `ncard_sphericalFixedPoints_span_even` |
| [`DirectionalConvergence.lean`](Papers/arxiv_2411_08798/DirectionalConvergence.lean) | Sec. 2.2 (`prop:dir-converge`, `rmk:rotational-sym`, `rmk:linear-comp`), App. B.2 (`eq:ODE-orth`, `lem:sym-breaking-app`, `prop:dir-converge-app`) | `lem_sym_breaking`, `orth_ode_sign_invariant`, `prop_dir_converge_app_of_assumpInfExp`, `prop_dir_converge_app`, `prop_dir_converge_of_assumpInfExp`, `prop_dir_converge`, `rmk_rotational_sym`, `rmk_linear_comp` |
| [`MildOverparameterization.lean`](Papers/arxiv_2411_08798/MildOverparameterization.lean) | Sec. 2.3 (`sec:gflow-mild-OP`) | `IsCollected`, `IsAbsCollected`, `prob_collect_eq_inv_card`, `prob_absCollect_eq_inv_card`, `prob_absCollect_nonzero_eq_inv_card`, `prob_collect_posOrthant_eq`, `prob_uncollected_le`, `prob_absNonzeroUncollected_le`, `prob_uncollected_ge_and_tendsto`, `prob_absNonzeroUncollected_ge_and_tendsto`, `mildOverparam_directional_convergence` |
| [`EquiangularAverage.lean`](Papers/arxiv_2411_08798/EquiangularAverage.lean) | Sec. 3 average fixed-point lemma (L460–488), App. C monotonicity (L976–995) | `avgVec`, `isSphericalFixedPoint_avgVec`, `equiangularAvgLoss`, `loss_avgVec_equiangular`, `deriv_equiangularAvgLoss_neg`, `loss_avgVec_strictAntiOn`, `loss_avgVec_one_lt_zero` |
| [`EquiangularCurvature.lean`](Papers/arxiv_2411_08798/EquiangularCurvature.lean) | App. C great-circle curvature (`eq:second-derivative`, L1001–1130), sphere minimum & $d = k$ maximum | `greatCirclePath`, `greatCircleLoss`, `deriv_greatCircleLoss_zero`, `secondDeriv_greatCircleLoss_zero`, `mode_curvature_eq`, `secondDeriv_pos_of_sum_sq_lt`, `equiangular_sum_inner_sq_of_orth_avg`, `sphere_local_min_of_beta_gt`, `sphere_local_max_of_finrank_eq` |
| [`SaddleToMinimum.lean`](Papers/arxiv_2411_08798/SaddleToMinimum.lean) | Sec. 3 (`thm:saddle-min`), App. C (`thm:saddle-min-app`, `eq:beta-lower-bound`, `eq:beta-upper-bound`, L1138–1147) | `criticalBeta`, `thm_saddle_min`, `thm_saddle_min_normHermite`, `informationExponent_le_natDegree_of_poly`, `dualSphereLoss_poly_eq_dualLossTrunc`, `thm_saddle_min_poly`, `det_nonEquiangularGram3`, `not_fixedPoint_avgVec_nonEquiangular_k3_of_linearIndependent`, `not_fixedPoint_avgVec_nonEquiangular_k3`, `isSphericalFixedPoint_avgVec_singular_k3` |
| [`Errata.lean`](Papers/arxiv_2411_08798/Errata.lean) | Compiled source discrepancies & boundary witnesses | `thm_saddle_min_k1_counterexample`, `thm_saddle_min_morse_index`, `fixed_points_odd_count_sphere_vs_projective`, `prop_dir_converge_even_zero_init_counterexample`, `avgVec_loss_k1_constant_counterexample`, `isCollected_odd_counterexample`, `isCollected_even_pos_inner_counterexample` |
| [`../arxiv-2411.08798.lean`](Papers/arxiv_2411_08798/) | Root re-export | Publicly imports all modules above |

## Formalization Notes

See [Formalization Notes](#formalization-notes) for five statement discrepancies and one non-singularity boundary remark (six items total) in `aistats.tex` (`arXiv:2411.08798v2`), each accompanied by a compiling Lean 4 witness under standard Lean axioms.

This document records statement discrepancies and omitted boundary hypotheses identified while formalizing `aistats.tex` (`arXiv:2411.08798v2`, `\end{document}` at line 1178). Every discrepancy below is witnessed by a compiling Lean 4 counterexample or boundary theorem under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2411_08798/Errata.lean) or [`SaddleToMinimum.lean`](Papers/arxiv_2411_08798/SaddleToMinimum.lean).

### 1. Strict-Saddle Regime Missing $k \ge 2$ and Morse Index $k - 1$ vs. $k$ (`thm:saddle-min`, `thm:saddle-min-app`)

- **Source location**: Section 3 (lines 497–511) and Appendix C (lines 1017–1031 and 1134).
- **Source claim**: Assuming only $d > k$, $\bar{w}$ is a strict saddle whenever $\beta < \frac{p^* - 2}{k + p^* - 2}$, and the Appendix C proof states at line 1134 that $\bar{w}$ "is a saddle point and it has index $k$."
- **Discrepancy**:
  1. When $k = 1$, $d = 2$ ($d > k$), $p^* = 3$, $\beta = 0 \in [0, \frac{p^*-2}{k+p^*-2}) = [0, 1/2)$, and $\sigma = \sigma^* = h_3$, the average vector $\bar{w} = v_0$ is a **strict local (and unique spherical global) minimum** rather than a strict saddle: $\mathrm{span}(v_0) \cap \bar{w}^\perp = \{0\}$ has dimension $0$, and every unit tangent direction $v_{\mathrm{dir}} \perp \bar{w}$ yields second derivative $+3 > 0$. Thus the strict-saddle conclusion requires multi-index multiplicity $k \ge 2$.
  2. For $k \ge 2$ and $d > k$ in the strict-saddle regime, the tangent space $\bar{w}^\perp$ has dimension $d - 1$, its negative-curvature subspace $\mathrm{span}(v_1, \dots, v_k) \cap \bar{w}^\perp$ has dimension $k - 1$ (since $\bar{w} \in \mathrm{span}(v)$ consumes one of the $k$ span dimensions), and the complementary $(\mathrm{span}(v))^\perp$ of dimension $d - k$ has strictly positive curvature. Hence the Morse index at $\bar{w}$ is $k - 1$ rather than $k$.
- **Lean 4 formalization & witnesses**:
  - Repaired statement: [`thm_saddle_min`](Papers/arxiv_2411_08798/SaddleToMinimum.lean) adds `2 ≤ k` explicitly in the strict-saddle branch and records `finrank ℝ W_neg = k - 1`.
  - Formal witnesses: [`thm_saddle_min_k1_counterexample`](Papers/arxiv_2411_08798/Errata.lean) ($k = 1, d = 2, p^* = 3, \beta = 0$) and [`thm_saddle_min_morse_index`](Papers/arxiv_2411_08798/Errata.lean) ($k - 1$ Morse index bound).

### 2. Unit-Sphere Isolated Fixed-Point Count $2(2^k - 1)$ vs. $2^k - 1$ for Odd $p^*$ (Section 2.2)

- **Source location**: Section 2.2, paragraph "Complete set of fixed points" (line 336).
- **Source claim**: "Geometrically, this gives us (for $p^*$ odd): $2^k - 1$ isolated fixed points and a subspace of fixed points that is $d - k$ which is an empty set for $d = k$."
- **Discrepancy**: Earlier on line 332 the eigenvectors are parameterized with $\xi_j \in \{(-1)^{p^*+1}, 1\} = \{1\}$ for odd $p^*$, matching Robeva's (2016) count of **positive-eigenvalue ($\lambda > 0$) equivalence classes / projective fixed lines**. However, on the unit sphere $\mathbb{S}^{d-1}$, the fixed-point equation $\sum_{j=1}^k \langle v_j, w \rangle^{p^*-1} v_j = \lambda w$ is invariant under $w \mapsto -w$ when $p^* - 1$ is even ($\lambda \mapsto -\lambda$), so both $+w$ and $-w$ are unit spherical fixed points. Consequently, inside $\mathrm{span}(v_1, \dots, v_k)$ there are **$2(2^k - 1)$** isolated fixed points on $\mathbb{S}^{d-1}$ for odd $p^* \ge 3$ (already $2 \neq 1$ at $k = 1, d = 2, p^* = 3$), while $2^k - 1$ counts only those with $\lambda > 0$.
- **Lean 4 formalization & witnesses**:
  - [`ncard_pos_orth_tensor_eigenvectors_odd`](Papers/arxiv_2411_08798/TensorFixedPoints.lean) proves the $2^k - 1$ count for $\lambda > 0$.
  - [`ncard_sphericalFixedPoints_span_odd`](Papers/arxiv_2411_08798/TensorFixedPoints.lean), [`fixed_points_odd_count_sphere_vs_projective`](Papers/arxiv_2411_08798/Errata.lean), and [`fixed_points_odd_k1_d2_witness`](Papers/arxiv_2411_08798/Errata.lean) prove the exact $2(2^k - 1)$ unit-sphere count and $k = 1, d = 2$ separation.

### 3. Even-$\sigma^*$ Directional Convergence Missing $|u_1(0)| > 0$ at $\ell = k$ (`prop:dir-converge`, `prop:dir-converge-app`)

- **Source location**: Section 2.2 (lines 359–362) and Appendix B.2 (lines 910–914), part (ii).
- **Source claim**: For even $\sigma^*$, assuming $|u_1(0)| = \dots = |u_\ell(0)| > \max_{j \in I} |u_j(0)|$ where $I = [k] \setminus [\ell]$, the flow converges to $\frac{1}{\sqrt{\ell}} \sum_{j=1}^\ell \operatorname{sgn}(u_j(0)) v_j$ (or coordinates $\operatorname{sgn}(u_j(0)) / \sqrt{\ell}$).
- **Discrepancy**: When $\ell = k$, the complement $I = \emptyset$, so the strict inequality $|u_\ell(0)| > \max_{j \in \emptyset} |u_j(0)|$ holds vacuously even when $u_1(0) = \dots = u_k(0) = 0$ (i.e. $w(0) \perp v_j$ for all $j$). In that case $w(0)$ is already an orthogonal-subspace fixed point ($w(t) \equiv w(0)$), so $u_j(t) \equiv 0 \not\to \pm 1/\sqrt{k}$ and the claimed target $\frac{1}{\sqrt{k}} \sum_j \operatorname{sgn}(0) v_j = 0$ does not lie on $\mathbb{S}^{d-1}$. Part (ii) holds once $|u_1(0)| > 0$ is assumed (automatic whenever $\ell < k$).
- **Lean 4 formalization & witnesses**:
  - Repaired statement: [`prop_dir_converge_app`](Papers/arxiv_2411_08798/DirectionalConvergence.lean) and [`prop_dir_converge`](Papers/arxiv_2411_08798/DirectionalConvergence.lean) add `u₀ 0 ≠ 0` / `⟪v 0, w₀⟫_ℝ ≠ 0` in the even-$\sigma^*$ branch.
  - Formal witness: [`prop_dir_converge_even_zero_init_counterexample`](Papers/arxiv_2411_08798/Errata.lean) constructs the concrete $k = \ell = 1, d = 2, p^* = 4$ ($\sigma = \sigma^* = h_4$) unit-sphere trajectory at $w_0 = e_1 \perp v_0 = e_0$.

### 4. Strict Monotonicity of $L_\beta(\bar{w})$ in $\beta$ Requires $k \ge 2$ (Section 3 & Appendix C)

- **Source location**: Section 3 (line 488) and Appendix C (lines 991–995).
- **Source claim**: $\frac{d}{d\beta} L_\beta(\bar{w}) < 0$ and $L_\beta(\bar{w})|_{\beta=0} > L_\beta(\bar{w})|_{\beta=1}$.
- **Discrepancy**: The derivative expression $-\sum_{p \ge p^*} \frac{c_p p}{2} \bigl(\frac{1 + (k - 1)\beta}{k}\bigr)^{p/2 - 1} (k - 1)$ vanishes identically when $k = 1$, making $L_\beta(\bar{w}) = C - \sum_{p \ge p^*} c_p$ constant in $\beta$. Strict negativity and strict decrease on $[0, 1]$ hold for all $k \ge 2$.
- **Lean 4 formalization & witnesses**:
  - Repaired statements: [`deriv_equiangularAvgLoss_neg`](Papers/arxiv_2411_08798/EquiangularAverage.lean), [`loss_avgVec_strictAntiOn`](Papers/arxiv_2411_08798/EquiangularAverage.lean), and [`loss_avgVec_one_lt_zero`](Papers/arxiv_2411_08798/EquiangularAverage.lean) assume `2 ≤ k`.
  - Formal witnesses: [`avgVec_loss_k1_constant`](Papers/arxiv_2411_08798/Errata.lean) and [`avgVec_loss_k1_constant_counterexample`](Papers/arxiv_2411_08798/Errata.lean).

### 5. Matrix Typo and Non-Singularity Boundary in the $k = 3$ Non-Equiangular Remark (Appendix C)

- **Source location**: Appendix C (lines 1138–1147; matrix display at lines 1141–1145).
- **Source claim**: For $k = 3$ with Gram matrix $\begin{pmatrix} 1 & \beta_1 & \beta_2 \\ \beta_1 & 1 & \beta_2 \\ \beta_1 & \beta_2 & 1 \end{pmatrix}$ and $\beta_1 \neq \beta_2$, the average vector $\bar{w}$ is not a fixed point because $\nabla L(\bar{w})$ is not parallel to $\bar{w}$.
- **Discrepancy & boundary note**:
  1. The displayed matrix at line 1144 has $(3,1)$-entry $\beta_1 \neq \beta_2 = (1,3)$, making it asymmetric and therefore not a Gram matrix when $\beta_1 \neq \beta_2$. Replacing the $(3,1)$-entry with $\beta_2$ yields the symmetric Gram matrix $A(\beta_1, \beta_2)$ with $\langle v_1, v_2 \rangle = \beta_1$ and $\langle v_1, v_3 \rangle = \langle v_2, v_3 \rangle = \beta_2$, whose determinant factors as $\det A(\beta_1, \beta_2) = (1 - \beta_1)(1 + \beta_1 - 2\beta_2^2)$.
  2. Under the paper's standing linear-independence assumption (`aistats.tex` line 130), $1 + \beta_1 \neq 2\beta_2^2$ holds automatically and $\bar{w}$ is never a spherical fixed point for $\sigma = \sigma^* = h_3$ whenever $\beta_1 \neq \beta_2$. Without linear independence, at the rank-2 collinear boundary $1 + \beta_1 = 2\beta_2^2$ (e.g., $\beta_1 = 0, \beta_2 = 1/\sqrt{2}$ with $v_1 + v_2 = \sqrt{2}\,v_3$), $\bar{w}$ becomes a spherical fixed point despite $\beta_1 \neq \beta_2$.
- **Lean 4 formalization & witnesses**: [`det_nonEquiangularGram3`](Papers/arxiv_2411_08798/SaddleToMinimum.lean), [`not_fixedPoint_avgVec_nonEquiangular_k3_of_linearIndependent`](Papers/arxiv_2411_08798/SaddleToMinimum.lean), [`not_fixedPoint_avgVec_nonEquiangular_k3_of_indep`](Papers/arxiv_2411_08798/SaddleToMinimum.lean), [`not_fixedPoint_avgVec_nonEquiangular_k3`](Papers/arxiv_2411_08798/SaddleToMinimum.lean) ($\beta_1 = 0, \beta_2 = 1/2$ in $\mathbb{R}^3$), and [`isSphericalFixedPoint_avgVec_singular_k3`](Papers/arxiv_2411_08798/SaddleToMinimum.lean) ($\beta_1 = 0, \beta_2 = 1/\sqrt{2}$).

### 6. `IsCollected` Missing Positive-Orthant / Sign Conditions in `sec:gflow-mild-OP`

- **Source location**: Section 2.3 (`\label{sec:gflow-mild-OP}`, lines 423–446; specifically line 427).
- **Source claim**: Defining $v_j$ to be *collected* by $w_i$ when $w_i(0)^T v_j > \max_{j' \neq j} w_i(0)^T v_{j'}$ (`IsCollected`), line 427 states: "By Proposition~\ref{prop:dir-converge}, if $v_j$ is collected by $w_i$ at initialization, then $w_i(t) \to v_j$ as $t \to \infty$," while line 430 states $P_{\mathrm{collect}} = 1/k$.
- **Discrepancy**:
  1. `IsCollected v j (W₀ i)` alone does not imply $W_i(t) \to v_j$:
     - For odd $p^*$ ($k = 2, d = 2, p^* = 3, \sigma = \sigma^* = h_3$), $w_0 = -v_0$ satisfies $\langle v_0, w_0 \rangle = -1 < 0 = \langle v_1, w_0 \rangle$ (`IsCollected v 1 w₀`), yet $w_0$ is already a spherical fixed point, so $w(t) \equiv -v_0 \not\to v_1$.
     - Even with $\langle v_0, w_0 \rangle > 0$, for even $\sigma^*$ ($k = 2, d = 2, p^* = 4, \sigma = \sigma^* = h_4$) the unit vector $w_0 = \frac{1}{\sqrt{5}} v_0 - \frac{2}{\sqrt{5}} v_1$ satisfies `IsCollected v 0 w₀` and $0 < \langle v_0, w_0 \rangle$, yet the spherical gradient flow $w(t) = \sin\varphi(t)\,v_0 - \cos\varphi(t)\,v_1$ with $\varphi(t) = \frac{1}{2}\arctan(\frac{4}{3}e^{-4t})$ converges to $-v_1 \neq v_0$.
  2. Applying `prop:dir-converge` part (i) directly requires restricting to the positive orthant $\forall j', \langle v_{j'}, w_0 \rangle \ge 0$ (and $\langle v_j, w_0 \rangle > 0$), which reduces the single-neuron collection probability from $1/k$ to $1/(k \cdot 2^k)$. Conversely, for even target activations $\sigma^*$, using magnitude collection `IsAbsCollected v j w₀` together with $\langle v_j, w_0 \rangle \neq 0$ (automatic for $k \ge 2$ and holding a.e. for $k = 1$) retains single-neuron probability $1/k$ and preserves all coupon-collecting upper and lower bounds, converging to $\mathrm{sgn}\langle v_j, w_0 \rangle v_j$.
- **Lean 4 formalization & witnesses**: [`mildOverparam_directional_convergence`](Papers/arxiv_2411_08798/MildOverparameterization.lean), [`prob_collect_posOrthant_eq`](Papers/arxiv_2411_08798/MildOverparameterization.lean), [`prob_absCollect_nonzero_eq_inv_card`](Papers/arxiv_2411_08798/MildOverparameterization.lean), [`prob_absNonzeroUncollected_le`](Papers/arxiv_2411_08798/MildOverparameterization.lean), [`isCollected_odd_counterexample`](Papers/arxiv_2411_08798/Errata.lean), and [`isCollected_even_pos_inner_counterexample`](Papers/arxiv_2411_08798/Errata.lean).
