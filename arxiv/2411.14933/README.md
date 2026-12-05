# Fast-Decaying Polynomial Reproduction (`arXiv:2411.14933`)

Lean 4 formalization of Giacomo Cappellazzo and Stefano De Marchi, *Fast-Decaying Polynomial Reproduction* (`arXiv:2411.14933`).

## Source & Attribution

- **Title**: *Fast-Decaying Polynomial Reproduction*
- **Author(s)**: Stefano De Marchi, Giacomo Cappellazzo
- **Copyright**: Copyright © 2026 Stefano De Marchi, Giacomo Cappellazzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.14933 (`arXiv:2411.14933`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, and main theorems below are proved unconditionally in Lean 4 under standard Lean axioms.

### Formalized Mathematical Results

- **Section 2 (Notations and Preliminaries)**: finite-set formulas for the separation radius $q_X$ and fill distance $h_{X,\Omega}$, ray parameterization of closed Euclidean cones, quasi-uniform node distributions ($q_X \le h_{X,\Omega} \le c_{\mathrm{qu}} q_X$), the interior-cone ray argument establishing $q_X \le h_{X,\Omega}$ whenever $q_X \le r$, local polynomial reproduction, Lebesgue-constant stability of nodal quasi-interpolation, stationary scaling $\gamma c_\gamma h_{X,\Omega} \le \delta \le c_\gamma h_{X,\Omega}$, existence of local polynomial reproduction on compact interior-cone domains, and global $\Pi_m(\mathbb{R}^d)$-unisolvency of reproducing node sets.
- **Section 3 (Fast-Decaying Polynomial Reproduction)**: fast-decay profiles $\varphi : \mathbb{R}_{\ge 0} \to \mathbb{R}$ with $\lim_{n\to\infty} \varphi(n+1)/\varphi(n) < 1$, fast-decaying polynomial reproduction (`HasFastDecayingPolyReproduction`), RL-RBF cardinal basis representation and exact constant reproduction, annulus-shell ball-packing bounds ($\#(X \cap E_n) \le 3^d (n+1)^{d-1}$), ratio-test summability and moment/Lebesgue stability $\sum_{j=1}^N \|x - x_j\|_2^\ell |u_j(x)| \le K q_X^\ell$ (Theorem 3.2), closed convex hull compactness and nonempty interior, and $O(h_{X,\Omega}^{m+1})$ uniform convergence in $L^\infty(\Omega)$ on quasi-uniform node sets for $f \in C^{m+1}(\Omega^*)$ (Theorem 3.3).
- **Section 4 (Moving Least Squares)**: positive definiteness of the weighted polynomial Gram matrix $G(x)$ under global unisolvency, Lagrange multipliers $\lambda(x)$ and MLS basis functions $a_j^*(x)$, exact reproduction of $\Pi_m(\mathbb{R}^d)$, quadratic energy optimality $\min \sum_i a_i(x)^2 / w(x, x_i)$ and primal weighted least-squares optimality $\min_{p \in \Pi_m(\mathbb{R}^d)} \sum_i (f(x_i) - p(x_i))^2 w(x, x_i)$, $C^\infty(\mathbb{R}^d)$ regularity of Gaussian MLS basis functions and approximants, the Shepard special case $m = 0$, explicit fast-decaying polynomial reproduction for Gaussian, exponential-linear, and general $\varphi$-weighted MLS on quasi-uniform node sets in compact interior-cone domains (Theorem 4.1), Matérn fast-decay profiles ($C^0$, $C^2$, $C^4$), and exponential decay of compactly supported local polynomial reproduction schemes under quasi-uniformity.
- **Section 5.3 (Algebraic-Decay Basis Functions)**: algebraic decay $\varphi(r) \le C_{\mathrm{alg}} r^{-k}$, equivalence with the Light–Cheney weighted supremum condition $\sup_{x > 1} |\varphi(x)|(1+x)^{d+m+1+\lambda} < \infty$ for $k > d + m + 1$, $p$-series summability and moment/Lebesgue stability separating the inner shell $E_0$, $O(h_{X,\Omega}^{m+1})$ uniform convergence for $k > d + m + 2$, and algebraic decay bounds $(c^2 + r^2)^\beta \le (M r^2)^\beta$ for inverse multiquadric radial profiles.

### Scope Boundaries

Sections 1 and 6 are introductory and concluding prose; Sections 5.1, 5.2, and 5.4 report numerical experiments (plots and error/Lebesgue-constant tables for univariate/bivariate test functions) and are outside the scope of deductive formalization.

## Module Structure

| Source Section | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 2 & Def. 3.1 | `Papers/arxiv_2411_14933/Preliminaries.lean` | `IsQuasiUniform`, `separationRadius_le_fillDistance_of_interiorCone`, `HasLocalPolyReproduction`, `quasiInterpolant`, `abs_quasiInterpolant_sub_le_of_sum_abs_le`, `IsStationaryScaling`, `exists_localPolyReproduction_compact_interiorCone`, `isPolyUnisolventOn_coe_of_reproducing`, `IsFastDecayProfile`, `HasFastDecayingPolyReproduction` |
| Section 3 (Thms. 3.2–3.3) | `Papers/arxiv_2411_14933/StabilityConvergence.lean` | `rlRbfBasis`, `rlRbfApproximant`, `sum_mul_rlRbfBasis_eq_of_mem_zero`, `fastDecayStabilityConst`, `ncard_inter_annulusShell_le`, `sum_norm_sub_pow_mul_abs_le_fastDecayStabilityConst`, `sum_abs_le_lebesgueConst_of_fastDecay`, `closedConvexHull`, `cDerivSeminorm`, `cNorm`, `supNormOn_sub_quasiInterpolant_le_cNorm` |
| Section 4 (MLS & $C^\infty$) | `Papers/arxiv_2411_14933/MovingLeastSquares.lean` | `mlsGramMatrix`, `posDef_mlsGramMatrix`, `mlsBasis`, `mlsApproximant`, `sum_mul_mlsBasis_eq`, `sum_sq_div_weight_mlsBasis_le`, `weighted_lsq_mlsPoly_le`, `contDiff_mlsApproximant_gaussianWeight`, `mlsApproximant_zero_eq_shepard` |
| Section 4 (Thm. 4.1 & Matérn) | `Papers/arxiv_2411_14933/FastDecayMLS.lean` | `mlsBasis_sq_le_of_localPolyReproduction`, `exists_fastDecay_gaussianMLS`, `exists_fastDecay_expLinearMLS`, `exists_fastDecay_profileMLS`, `isFastDecayProfile_maternC0Profile`, `isFastDecayProfile_maternC2Profile`, `maternC4Profile`, `isFastDecayProfile_maternC4Profile`, `abs_le_exp_of_localPolyReproduction_of_isQuasiUniform` |
| Section 5.3 | `Papers/arxiv_2411_14933/AlgebraicDecay.lean` | `HasAlgebraicDecay`, `summable_annulus_rpow_of_gt_add_one`, `lightCheney_bddAbove_of_hasAlgebraicDecay`, `algebraicDecayStabilityConst`, `sum_norm_sub_pow_mul_abs_le_of_algebraicDecay`, `supNormOn_sub_quasiInterpolant_le_of_algebraicDecay`, `invMultiquadricProfile`, `invMultiquadricProfile_le_mul_sq_rpow`, `hasAlgebraicDecay_invMultiquadricProfile` |
| Root Export | `Papers/arxiv_2411_14933.lean` | Re-exports all modules in `Papers.arxiv_2411_14933` |
